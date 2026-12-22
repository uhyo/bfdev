# bfdev (working name)

A development environment for writing **serious programs directly in Brainf\*ck**:
run them, test them and debug them from the command line.

It is built to be driven by AI agents as much as by people:

- every command is **non-interactive and deterministic** (input never comes from a
  terminal unless you ask for `--stdin`, and the default input is empty),
- every command has **`--json` output**, and errors always carry `line:col`,
- output is **bounded** (step limit, 10 s default timeout, output cap, trace line cap),
- exit codes tell you what happened without parsing anything.

There is no other language that compiles to BF here. You write the eight commands;
bfdev only adds things that make them easier to write, check and debug.

## Build

```sh
cargo build --release
./target/release/bfdev --help
```

Written in Rust: a single binary, and fast enough for programs that run billions
of steps (about 700M plain steps/s on one core; clear, move/multiply and scan loops
run in one go).

## Source format

A `.bf` file is ordinary BF plus a few extensions. `bfdev strip` removes them and
gives back portable BF (it notes on stderr when `{config}` settings are dropped).

| Syntax | Meaning |
| --- | --- |
| `>*91` | The command repeated 91 times (also `+*N`, `-*N`, `<*N`, `.*N`). `strip` writes it out. |
| `// text` | Line comment. Anything after `//` is ignored, so `.` `,` `-` in prose are safe there. |
| `#` | Breakpoint marker. `debug` stops here; `run --dump-markers` prints the state here. |
| `{p=3 c=0}` | Assertion, checked at run time (and statically for `p=`). |
| `{mark F}` | Remember the current pointer position as `F` (for frames that move). `{mark F=p-15}` records a computed position instead. |
| `{layout F: sum=0 carry=+1}` | Names for cells relative to mark `F`, shown in state dumps and usable in assertions. `{layout n=1 ch=2}` names fixed cells. |
| `{config cells=16 eof=keep}` | The program's own semantics. Command-line flags override it. |
| `{nowrap}` | From here to `{wrap}` or the end of the enclosing loop body, `+` and `-` stop with an overflow error instead of wrapping. |

`{config}` keys: `cells` (8, 16 or 32 bits), `overflow` (`wrap` or `error`), `eof`
(`zero`, `keep` or `max`), `negative` (`error` or `allow`), `tape_limit`, `max_steps`,
`timeout` (seconds), `max_output` (bytes). `check` reports unknown keys and bad values.

Every other character is a comment, as in plain BF. `check` warns when a `.` `,` or `-`
looks like punctuation inside prose (`Hello, world.` runs `,` and `.`), and when a
`{...}` is written inside a `//` comment, where it would be ignored.

### Assertions

Inside `{...}`, write one or more comparisons separated by spaces or commas. Each
side is an integer expression:

| Term | Meaning |
| --- | --- |
| `p` | pointer position |
| `c` | current cell |
| `@N` | cell N |
| `@+N`, `@-N` | the cell N to the right / left of the pointer |
| `@F+N` | the cell N to the right of mark `F` |
| `name` | the value of a cell named in `{layout}` (or `@name`) |
| `F` | the position recorded by `{mark F}` (when `F` is not a layout name) |
| `steps`, `out` | steps so far, output bytes so far |
| `read` | input bytes read so far |
| `last` | the byte the last `,` read (-1 at the end of the input) |
| `12`, `0x1f`, `'A'`, `'\n'` | constants |

Combine terms with `+ - * / %` and parentheses (`/` and `%` round toward minus
infinity, so `p%9` is never negative). `@F+3` is the cell at F+3; write `(@F)+3` to add
3 to the cell at F.

Operators are `=` (or `==`), `!=`, `<`, `<=`, `>`, `>=`. Inside parentheses a
comparison is a value, 1 if true and 0 if false, so `{(flag=0) <= (@-14=1)}` says "if
flag is 0 then @-14 is 1". As a special left side,
`@A:B` checks every cell from A to B, each written as above (`@5:9`, `@+1:+8`,
`@F+1:F+8`).

Examples:

```bf
{p=4}                       // the pointer is at cell 4
{c<10 @5:9=0}               // the cell is a digit and cells 5..9 are clear
{assert c!=','}
{p=F+2 @+1:+6=0}            // relative to a mark
{p%9=0}                     // on a 9-cell record boundary
{op + cl <= 1}              // at most one of two flags is set
{@1 = @4*10 + @3}           // n = 10*(n/10) + n%10 after a divmod
{last='\n' (c=0)+(c=1)=1}    // just read a newline; the cell is a 0/1 flag
```

`p`, `c`, `read`, `last`, `steps`, `out`, `nowrap` and `wrap` are reserved and cannot be layout or mark
names. `check` reports a name that is neither a layout name nor set by any `{mark}`.

When an assertion fails, the message shows both sides and the cells it read, e.g.
`left side is 42; right side is 46; @1=42 @4=4 @3=6`.

`{p=N}` and `{p=F+N}` also tell the static analysis where the pointer is. After a scan
loop such as `[>]` the absolute position is unknown; an assertion re-anchors it.

### Marks and moving frames

Large BF programs often keep their working cells in a "frame" that moves along the
tape (a stack, a list of records, an interpreter's code pointer). Absolute positions
mean nothing there, so name the frame instead:

```bf
{layout F: second=-2 top=-1 flag=0 digit=+1 tmp=+2}
+[                      // main loop, one token per iteration
  {mark F}              // the frame starts at the flag cell
  ...
  >>{p=F+2 @F+3:F+8=0}  // checked against this iteration's F
  ...
  <{p=F+1}              // the frame moved one cell right
]
```

- At run time, `{mark F}` records the pointer and `{p=F+2}` compares against it.
  Failures name the annotation and the actual value.
- Statically, `check` and `annotate` count from the mark, so lines show `p=F+2` instead
  of `p=?`, and a `{p=F+2}` that the code cannot reach is an error before running.
- A loop whose body ends where it began is "balanced", and the position after it is
  known. A `{p=...}` just before `]` can tell the analysis that a body returns to its
  start even when it contains data-dependent loops (like the classic divmod).
- `check --loops` lists every loop with its entry position and how far one iteration
  moves the pointer, so an unintended moving loop stands out.
- `check` warns about a loop whose body changes cells, moves both right and left, and
  still ends a fixed distance from where it started: that is usually a miscounted `<`
  or `>`. When the walk is intended, put an assertion such as `{mark W}` or `{p=...}`
  inside the loop; for a body that runs at most once, end it with `{c=0}`.
- The if-zero idiom `>+<[>-]>[- ... >]<<` (and its mirror with `<`) is recognised: its
  second loop gets no warning, and the pointer is known again after it, two cells
  past where the first loop started.
- A mark set inside a loop or an if-style body is only known after it when every path
  sets it to the same place; otherwise `{p=F+2}` after it is checked at run time only
  (`check` says so as an info).
- Several frames can share field names: with `{layout F: m=0 cy=1}` and
  `{layout K: m=-2 d=3}`, write `F.m` and `K.m` (a plain `m` is then an error, since it
  is ambiguous). `K.cy` also works: a field of another layout counted from mark `K`,
  when that field has one offset. Qualified names work in assertions, `--when` and test
  keys, and dumps show them as `K.m(@2)=0`.
- Dumps from `run`, `debug` and failed tests show the marks and the `{layout}` names
  with their cells and values, e.g. `names [frame F]: top(@11)=5 tmp(@14)=0`. Text dumps
  list fixed names and the names of the mark set most recently; `--all-names` lists the
  names of every mark, and `--json` always does.

`examples/brackets/brackets.bf` (a bracket-matching checker with a stack) is a complete
program written this way. [examples/](examples/README.md) has more, from a decimal printer
to a sieve of Eratosthenes and a BF interpreter in BF.

### Overflow checks for one part of a program

Most BF programs rely on 8-bit wrapping somewhere, so `--overflow error` is too strict
for the whole program. `{nowrap}` turns the check on for one part instead: it lasts
until `{wrap}` or until the `]` that ends the loop body it is in, whichever comes
first.

```bf
[                       // one decimal digit per iteration
  {nowrap}              // a counter here must never pass 255
  >+<-
]                       // wrapping is allowed again after the loop
```

## Commands

| Command | What it does |
| --- | --- |
| `check FILE` | Brackets (with the position of the unmatched one), annotation syntax, lints, static pointer check. `--loops` lists loops; `--allow CODE` hides a lint. |
| `annotate FILE` | Prints each line with the pointer position known statically at its start and end (`--rle` adds run lengths). |
| `run FILE` | Runs the program. Output goes to stdout. On an error, the state goes to stderr. |
| `debug FILE` | Runs to a stop and prints the state: breakpoints, `#` markers, a step number or a condition. |
| `trace FILE` | One line per executed command (pointer and cell shown after it), with filters and a line cap. |
| `profile FILE` | Hottest loops (entries, iterations, steps with and without nested loops) and hottest lines. |
| `test PATH...` | Runs `*.bftest.toml` test files. |
| `strip FILE` | Prints portable BF. |

Shared options for `run`, `debug`, `trace` and `profile`:

```
--cells 8|16|32          cell width (default 8)
--overflow wrap|error    what + and - do at the edges (default wrap)
--eof zero|keep|max      what , reads at end of input (default zero)
--negative error|allow   whether the pointer may go left of cell 0 (default error)
--max-steps N            stop after N commands
--timeout SECONDS        wall-clock limit, 0 for none (default 10)
--max-output BYTES       output cap (default 1 MiB)
--tape-limit CELLS       tape size cap (default 16M cells)
-i/--input TEXT          input, with escapes \n \t \r \0 \\ \xHH
--input-file F, --stdin  other input sources
--tape 5,0,3 --ptr 1     start from a prepared tape (handy for fragments)
--around N / --window A:B  which cells to show in a state dump
```

### Exit codes

| Code | Meaning |
| --- | --- |
| 0 | finished normally (for `debug`: stopped where asked) |
| 1 | runtime error: pointer left of 0, overflow with `--overflow error`, failed assertion |
| 2 | bad command line |
| 3 | limit reached: steps, timeout or output |
| 4 | a test failed |
| 5 | the program does not parse (unmatched bracket, bad annotation), or `check` found errors |

### Debugging without a session

Because runs are deterministic, `debug` has no interactive session. Instead of
"continue", run again and ask for a later stop:

```sh
bfdev debug prog.bf -i "42" --break 12:5            # first time line 12 col 5 is reached
bfdev debug prog.bf -i "42" --break 12:5 --hit 3    # third time
bfdev debug prog.bf -i "42" --break 12 --stops 5    # the first five stops, one dump each
bfdev debug prog.bf --until-step 1000000            # exactly after 1,000,000 commands
bfdev debug prog.bf --when "@7>200" --when "p>=40"  # when a condition becomes true
bfdev debug prog.bf --when "sum + carry > 9"         # conditions use the same expressions
bfdev debug prog.bf --break "PLUS case"             # lines whose // comment contains the text
```

Each dump says why it stopped, the next command with its source line, the loops it is
inside (labelled with nearby `//` comments), the pointer, a window of the tape, the
output so far and how much input was read. With `--json` it is one object per stop.

A breakpoint on a `[` stops each time the loop is entered, not on every iteration
(put it on the first command inside the loop for that). When the program ends before
any stop, the dump says so: `never reached --break 12:5`, `--when @7>200 never became
true`, or that there were fewer stops than `--hit`.

Breakpoints and markers use the fast interpreter. `--until-step` and `--when` step one
command at a time (about 140M steps/s) so that they stop at exactly the right step.

### Step counts

`steps` always counts BF commands as a plain interpreter would execute them. `[` and
`]` count once each time they run. Loops the optimizer runs in one go still add every
command they stand for, so a timeout after 2 seconds can report hundreds of billions
of steps. The optimized interpreter produces the same count
and the same error location, which the test suite checks against the plain one on
random programs, some of them with marks and assertions (4,000 in `cargo test`;
`BFDEV_FUZZ=300000 cargo test --release fast_matches` for a longer run).

## Tests

```toml
# from the test files under examples/
[[case]]
name = "rev: word"
program = "rev.bf"        # relative to this file
input = "stressed"
output = "desserts"

[[case]]
name = "decimal: 255"
program = "decimal.bf"
input_bytes = [255]       # when a TOML string cannot express the bytes
output = "255\n"

# Test a fragment on a prepared tape
[[case]]
name = "divmod fragment: 123 / 10"
code = "[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]"
tape = [123, 0, 10]
expect_tape = [0, 123, 7, 3, 12, 0]
expect_ptr = 0

# Test one part of a program, with the program's {layout} and {config}
[[case]]
name = "norm: a = 128 with cy = 5"
program = "factorial.bf"
from = "at a: normalize once more"   # the first line of the part (text or a line number)
until = "// d = a"                    # the line after it; without it, to the end of the file
marks = { F = 1 }                     # as if {mark F} had run at @1
ptr = 2
tape_at = { cy = 5, a = 128 }         # cells by name or address
expect_at = { cy = 17, a = 8 }

[[case]]
name = "fails its own assertion"
program = "sum-buggy.bf"
input = "34"
expect_error = "assert_failed"
```

Keys of a case:

| Key | Meaning |
| --- | --- |
| `name` | shown in the report; `--filter` matches it |
| `program` / `code` | a file (relative to the test file) or inline code |
| `input` / `input_bytes` / `input_file` | the program's input |
| `output` / `output_bytes` / `output_file` | the expected output |
| `from`, `until` | run only part of `program`: from the line containing the `from` text (or that line number) up to, not including, the `until` line; the `from` text must be on one line only, and `until` is the first line after it with that text |
| `marks` | marks to set before the run, e.g. `{ F = 3 }` |
| `tape`, `ptr` | start from these cells and this pointer position |
| `tape_at` | more starting cells by address: `"5"`, `"F+3"`, `"F+13*2+1"`, a layout name, or a range such as `"F+1:F+8"`; a mark or layout name here stands for its address |
| `expect_tape` | cells from @0 on; only these are compared unless `rest_zero = true` |
| `expect_at` | expected cells by address, like `tape_at`; other cells are not checked, unless `rest_zero = true`: then every other cell must be 0 |
| `expect_read` | how many input bytes the program read |
| `expect_ptr` | the pointer at the end |
| `expect_error` | a runtime error kind, e.g. `assert_failed`, `negative_pointer` |
| `config` | semantics for this case |

A case must check at least one thing. A file may set `program = "..."` and
`[config]` (same keys as `{config}`) for all its cases. `bfdev test` with a directory
runs every `*.bftest.toml` under it. Output that is not valid UTF-8 is shown with
escapes such as `\xff`.

## Debugging walkthrough

`examples/sum-buggy/sum-buggy.bf` should print the sum of two digits but has a bug.

```console
$ bfdev run examples/sum-buggy/sum-buggy.bf -i 34
== error at examples/sum-buggy/sum-buggy.bf:7:1 (step 70)
error: assertion {p=2 @1<10} failed: `@1<10` but actual value is 12
    7 | {p=2 @1<10}             // @1 should now be a number 0..9
      | ^ next: {assert}
ptr=2 cell=0
tape: @0=51 @1=12 [@2=0] @3=0 ...
```

`@1` should be 4 but is 12, so the loop before it subtracted 40 instead of 48.

```console
$ bfdev debug examples/sum-buggy/sum-buggy.bf -i 34 --break 6 --around 2
== breakpoint at examples/sum-buggy/sum-buggy.bf:6:1 (step 9) [6]
    6 | [<-------->-]           // subtract 48 from @1 (counter * 8)
      | ^ next: [
ptr=2 cell=5
tape: @0=51 @1=52 [@2=5] @3=0 @4=0
```

The counter is 5, not 6: line 5 has one `+` too few.

## Tips for writing large programs

- Write the memory layout with `{layout}` at the top, and put `{p=N}` (or `{p=F+N}`)
  after anything that moves the pointer by an unknown amount. Run `bfdev annotate` to
  see where the pointer is on every line, and `bfdev annotate --rle` to see each line's
  run lengths (`29- 2>`) when counting long runs by eye.
- In code that moves, `{mark F}` at the top of the loop and `{p=F+N}` plus
  `{@F+1:F+8=0}`-style checks of the frame catch off-by-one moves where they happen.
- Test routines on their own: write a case with `from`/`until` that runs just that
  part of the program on a prepared tape (`marks`, `tape_at`, `expect_at`), so the test
  keeps up with the program. `code` with inline BF works for a routine not written yet.
- Write long runs as `>*210` rather than counting 210 `>` by eye. Messages, `profile` and
  `annotate` then point at short lines.
- Put comments after `//`. Bare prose is legal BF comment text, but punctuation in it
  runs as commands.
- When something hangs, `run` stops at the timeout and shows which loop it was in;
  `profile` shows where the time goes.

## Website

`site/index.html` is a one-page introduction for people; this README stays the
reference. Open the file in a browser to preview it. It is written by
`python3 scripts/site.py`, which holds the code samples (copied from real runs), and
`.github/workflows/pages.yml` publishes `site/` to GitHub Pages.

## Development

```sh
cargo test     # unit tests, CLI tests, and the fast-vs-plain interpreter fuzz test
```
