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

A `.bf` file is ordinary BF plus three extensions. `bfdev strip` removes them and
gives back portable BF.

| Syntax | Meaning |
| --- | --- |
| `// text` | Line comment. Anything after `//` is ignored, so `.` `,` `-` in prose are safe there. |
| `#` | Breakpoint marker. `debug` stops here; `run --dump-markers` prints the state here. |
| `{p=3 c=0}` | Assertion, checked at run time (and statically for `p=`). |
| `{config cells=16 eof=keep}` | The program's own semantics. Command-line flags override it. |

Every other character is a comment, as in plain BF. `check` warns when a `.` `,` or `-`
looks like punctuation inside prose (`Hello, world.` runs `,` and `.`).

### Assertions

Inside `{...}`, write one or more comparisons separated by spaces:

| Left side | Meaning |
| --- | --- |
| `p` | pointer position |
| `c` | current cell |
| `@N` | cell N |
| `@N:M` | every cell from N to M |
| `steps`, `out` | steps so far, output bytes so far |

Operators are `=` (or `==`), `!=`, `<`, `<=`, `>`, `>=`. Values are integers, `0x..`
or character literals like `'A'` and `'\n'`. Examples: `{p=4}`, `{c<10 @5:9=0}`,
`{assert c!=','}`.

`{p=N}` also tells the static analysis where the pointer is. After a scan loop such
as `[>]` the position is unknown; an assertion re-anchors it.

## Commands

| Command | What it does |
| --- | --- |
| `check FILE` | Brackets (with the position of the unmatched one), annotation syntax, lints, static pointer check. |
| `annotate FILE` | Prints each line with the pointer position known statically at its start and end. |
| `run FILE` | Runs the program. Output goes to stdout. On an error, the state goes to stderr. |
| `debug FILE` | Runs to a stop and prints the state: breakpoints, `#` markers, a step number or a condition. |
| `trace FILE` | One line per executed command, with filters and a line cap. |
| `profile FILE` | Hottest loops (entries, iterations, steps including nested loops) and hottest lines. |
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
| 5 | the program does not parse (unmatched bracket, bad annotation) |

### Debugging without a session

Because runs are deterministic, `debug` has no interactive session. Instead of
"continue", run again and ask for a later stop:

```sh
bfdev debug prog.bf -i "42" --break 12:5            # first time line 12 col 5 is reached
bfdev debug prog.bf -i "42" --break 12:5 --hit 3    # third time
bfdev debug prog.bf -i "42" --break 12 --stops 5    # the first five stops, one dump each
bfdev debug prog.bf --until-step 1000000            # exactly after 1,000,000 commands
bfdev debug prog.bf --when "@7>200" --when "p>=40"  # when a condition becomes true
```

Each dump says why it stopped, the next command with its source line, the loops it is
inside (labelled with nearby `//` comments), the pointer, a window of the tape, the
output so far and how much input was read. With `--json` it is one object per stop.

Breakpoints and markers use the fast interpreter. `--until-step` and `--when` step one
command at a time (about 140M steps/s) so that they stop at exactly the right step.

### Step counts

`steps` always counts BF commands as a plain interpreter would execute them. `[` and
`]` count once each time they run. The optimized interpreter produces the same count
and the same error location, which the test suite checks against the plain one on
200,000 random programs.

## Tests

```toml
# examples/examples.bftest.toml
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

[[case]]
name = "fails its own assertion"
program = "sum-buggy.bf"
input = "34"
expect_error = "assert_failed"
```

A file may set `program = "..."` and `[config]` (same keys as `{config}`) for all its
cases. `bfdev test` with a directory runs every `*.bftest.toml` under it.

## Debugging walkthrough

`examples/sum-buggy.bf` should print the sum of two digits but has a bug.

```console
$ bfdev run examples/sum-buggy.bf -i 34
bfdev: error: assertion {p=2 @1<10} failed: `@1<10` but actual value is 12
== error at examples/sum-buggy.bf:7:1 (step 70)
    7 | {p=2 @1<10}             // @1 should now be a number 0..9
      | ^ next: {assert}
ptr=2 cell=0
tape: @0=51 @1=12 [@2=0] @3=0 ...
```

`@1` should be 4 but is 12, so the loop before it subtracted 40 instead of 48.

```console
$ bfdev debug examples/sum-buggy.bf -i 34 --break 6 --around 2
== breakpoint at examples/sum-buggy.bf:6:1 (step 9) [6]
    6 | [<-------->-]           // subtract 48 from @1 (counter * 8)
      | ^ next: [
ptr=2 cell=5
tape: @0=51 @1=52 [@2=5] @3=0 @4=0
```

The counter is 5, not 6: line 5 has one `+` too few.

## Tips for writing large programs

- Write the memory layout as a comment at the top, and put `{p=N}` after anything that
  moves the pointer by an unknown amount. Run `bfdev annotate` to see where the pointer
  is on every line.
- Build routines as fragments and test each one with `code`, `tape` and `expect_tape`
  before pasting it into the program.
- Put comments after `//`. Bare prose is legal BF comment text, but punctuation in it
  runs as commands.
- When something hangs, `run` stops at the timeout and shows which loop it was in;
  `profile` shows where the time goes.

## Development

```sh
cargo test     # unit tests, CLI tests, and the fast-vs-plain interpreter fuzz test
```
