# bfdev

A development environment for writing **serious programs directly in Brainf\*ck**:
run them, test them, debug them and prove their routines correct from the command line.

## Quick start

```sh
curl -fsSL https://raw.githubusercontent.com/uhyo/bfdev/master/install.sh | sh
bfdev guide        # a short handbook, built in
```

The script installs a prebuilt binary for Linux or macOS into `~/.local/bin`. With
Rust installed, `cargo install bfdev` works too; on Windows, download the zip from
[Releases](https://github.com/uhyo/bfdev/releases).

`bfdev guide` covers the workflow, the syntax, tests, debugging, proofs and common
pitfalls in a few pages, and always matches the installed version. A first program:

```bf
// digit.bf: n becomes the character '0'+n
{layout n=0 t=1}
{requires p=0 n<=9 t=0 modifies n}
>++++++[-<++++++++>]<     // n += 48
{ensures p=0 n=old(n)+48 t=0}
.
```

```console
$ bfdev check digit.bf
digit.bf: 0 error(s), 0 warning(s); 22 commands, 1 loops (max depth 1), 2 assertions
$ bfdev run digit.bf --tape 7
7
$ bfdev prove digit.bf
digit.bf:3:1 {requires p=0 n<=9 t=0 modifies n}
  proved: ran all 10 inputs that satisfy the requires (0ms)
1 contract(s): 1 proved, 0 failed, 0 not proved
```

Proofs of larger routines use the [z3](https://github.com/Z3Prover/z3) SMT solver,
which you install separately: `pip install z3-solver` (any OS) or `brew install z3`
(macOS). Use a recent one (see [Proving a contract](#proving-a-contract-for-every-input)).
Everything else needs only bfdev, and small contracts prove without z3 by running
every input.

### For AI agents

Agents should run `bfdev guide` before writing a program, rather than read this
README, which is the full reference.

- **Claude Code:** install the plugin, which adds a `bfdev` skill:
  `/plugin install bfdev --marketplace uhyo/bfdev`
  (on older versions, `/plugin marketplace add uhyo/bfdev` and then
  `/plugin install bfdev@bfdev`). You can also copy
  [`skills/bfdev/`](skills/bfdev/SKILL.md) into `~/.claude/skills/`.
- **Other agents:** add a line like this to `AGENTS.md` or the agent's instructions:
  "Write Brainf*ck with the bfdev CLI. Run `bfdev guide` before you start."

## What it offers

bfdev is built to be driven by AI agents as much as by people:

- every command is **non-interactive and deterministic** (input never comes from a
  terminal unless you ask for `--stdin`, and the default input is empty),
- every command has **`--json` output**, and errors always carry `line:col`,
- output is **bounded** (step limit, 10 s default timeout, output cap, trace line cap),
- exit codes tell you what happened without parsing anything.

Its biggest strength is **verification**. A routine can carry a contract,
`{requires ...}` ... `{ensures ...}`, and `bfdev prove` shows that the contract holds
for every input it allows: by running every input when there are few, or with the z3
SMT solver, using loop invariants and inner contracts as summaries. It also checks
that the routine touches no cell the contract does not name, and when a contract does
not hold it prints an input that breaks it. The examples carry 147 contracts, all
proved, among them a bubble sort proved to return its input sorted. See
[Contracts and proofs](#contracts-and-proofs).

## Building from source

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
| `{requires ...}` `{ensures ...}` | A contract for the code between them: what must hold before, what holds after (`old(x)` is a value from before), and with `modifies` which cells may change. Checked on every run; `bfdev prove` checks it for every input. See [Contracts and proofs](#contracts-and-proofs). |
| `{invariant ...}` | Right after a loop's `[`: what holds each time the loop condition is tested. Used by `bfdev prove --method smt`. |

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
| `@(e)` | the cell at the position e, e.g. `@(next0(F))` |
| `next0(e)`, `prev0(e)` | the position of the first zero cell at or right of / at or left of position e |
| `min(a,b)`, `max(a,b)` | the smaller / larger of two values |
| `steps`, `out` | steps so far, output bytes so far |
| `read` | input bytes read so far |
| `last` | the byte the last `,` read (-1 at the end of the input) |
| `12`, `0x1f`, `'A'`, `'\n'` | constants |

Combine terms with `+ - * / %` and parentheses (`/` and `%` round toward minus
infinity, so `p%9` is never negative). `@F+3` is the cell at F+3; write `(@F)+3` to add
3 to the cell at F.

Operators are `=` (or `==`), `!=`, `<`, `<=`, `>`, `>=`. Inside parentheses a
comparison is a value, 1 if true and 0 if false. Comparisons combine with `&&`, `||`,
`=>` (implies) and `!(...)`, so `{flag=0 => @-14=1}` says "if flag is 0 then @-14 is
1" and `{p=F || p=F+1}` that the pointer is at one of two places; `&&` binds tighter
than `||`, which binds tighter than `=>`. Prefer these to sums and products of 0/1
values such as `(a=1)*(b=2)`: they mean the same, but the solver handles them far
better. As a special left side,
`@A:B` checks every cell from A to B, each written as above (`@5:9`, `@+1:+8`,
`@F+1:F+8`). The ends may also be position expressions, as in `@F:p-1` (from F up to
just before the pointer) or `@F:next0(F)-1` (the whole string at F); when the end is
before the start, the range is empty and the check passes.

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
{p=G => @G+1:G+3=0}          // when at G, the next three cells are clear
{max(@A,@A+1)=@A+1}         // the second cell is the larger
```

`p`, `c`, `read`, `last`, `steps`, `out`, `nowrap`, `wrap`, `next0`, `prev0`, `min`, `max` and the
contract words (`requires`, `ensures`, `invariant`, `modifies`, `reads`, `decreases`,
`old`) are reserved and cannot be layout or mark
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

### Contracts and proofs

A contract describes one routine: what it needs, what it produces, and which cells
it may change. Put `{requires ...}` before the code and `{ensures ...}` after it, in
the same loop body.

```bf
// The classic divmod: n 0 d 0 0 0 0 becomes 0 n d-n%d n%d n/d 0 0
{layout D: n=0 d=2 r=3 q=4}
{requires mark D d>=2 @D+1=0 @D+3:D+6=0 modifies @D:D+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
{ensures p=D n=0 @D+1=old(n) q=old(n)/old(d) r=old(n)%old(d) d=old(d)-r}
```

- `requires`: conditions on the cells when the routine starts. It may set marks
  (`mark D`), which are set before its conditions are checked. A failure here means
  the caller is at fault.
- `ensures`: conditions when the routine ends. `old(e)` is the value `e` had when the
  `requires` ran. A failure here means the routine is at fault.
- `modifies a b @D+3:D+5` (in either annotation): the cells the routine may change.
  A range may have expression ends: `modifies @S:next0(S)`.
- `reads @S:next0(S)` (in the requires): cells the routine may look at without
  changing them. Naming them matters for `bfdev prove`, which allows the code to
  touch only cells the contract names.
  Every other cell that the contract names must end with the value it started with.
  Without `modifies` nothing is checked about which cells change.
- `{invariant ...}` right after a loop's `[`: what holds each time the loop
  condition is tested. It may use `old(...)`, and `decreases e` names a value that goes
  down on every pass (without it, the loop's own cell must go down).

`run`, `debug` and `test` check contracts like other assertions: the `requires` and
the `ensures` when they are reached, and an invariant at the start of each pass.

#### Proving a contract for every input

`bfdev prove FILE...` shows that each contract holds for every input its `requires`
allows, with the code finishing, and without the code touching any cell the contract
does not name. That last rule is what makes the proof mean something: a cell the
contract does not mention could hold anything, so the routine may not read it.

```
$ bfdev prove divmod.bf
divmod.bf:9:1 {requires mark D d>=1 @D+1=0 @D+3:D+6=0 modifies @D:D+4}
  FAILED: fails for 255 of 65,280 inputs; first: n=1 d=1: touches @D-3, which the contract does not name (add it to the requires, or to modifies) (1.0s)
  at 10:33: [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
1 contract(s): 0 proved, 1 failed, 0 not proved
```

Proving this routine found two things its usual description leaves out: it needs
`d>=2` (with `d=1` the pointer ends three cells left of `n`), and it reads a seventh
cell, `D+6`, which must be 0.

There are two methods. `--method auto` (the default) picks one per contract.

| Method | How | Good for |
| --- | --- | --- |
| `exhaustive` | Runs the code once for every value of the cells the contract names, keeping the inputs the `requires` allows. With 8-bit cells this is a complete proof, termination included, for routines with two or three free cells. A cell fixed with `x=0` in the `requires` counts as one value; `x<=25` narrows it. | Any code, including loops that move the pointer. Needs no invariants. |
| `smt` | Runs the code symbolically and asks an SMT solver (z3) to show every condition for all values at once. | Routines with many input cells, or loops that run a long time. Needs an `{invariant}` on loops that are not simple. |

`auto` runs a contract with at most 4,096 inputs and no loop invariants or contracts
inside it with `exhaustive`. Every other contract goes to `smt` first, which is
usually far faster; if `smt` cannot decide, `auto` falls back to `exhaustive` when the
inputs fit in `--max-cases` (default 1,048,576), and the message says what the solver
could not decide. When that fallback is possible, the solver only gets a short look
(3 seconds per condition) before it.

z3 gets 20 seconds per condition (`--smt-timeout`). A condition it gives up on is
tried once more in a fresh solver, racing two configurations, since a long session
can slow the solver down. A hard condition may still need a longer timeout, e.g.
`--smt-timeout 60`.

With `smt`, each loop is handled in one of three ways:

- clear, move and multiply loops (`[-]`, `[->+<]`, `[->++>+<<]`) are summarized
  without help;
- a loop without an invariant that stops after a few passes is followed pass by pass,
  each pass taken only when its cell is non-zero. That covers an `if` like
  `[-[-<<+>>]]`, the if-zero idiom `>+<[>-]>[- ... >]<<` (both of its loops stop after
  one pass), and a counter set to a small number, like `>+*48[- ... ]`: prove follows
  up to 2 passes of any loop, and up to 64 when the loop's cell is at most 64 where the
  loop starts;
- any other loop needs an `{invariant ...}`. prove then shows that it holds when the
  loop is reached, that one pass keeps it, and that the loop's cell (or `decreases`)
  goes down. After the loop it knows only the invariant and that the cell is 0.

```bf
{layout M: a=0 b=1 prod=2 tmp=3}
{requires mark M prod=0 tmp=0 modifies a prod}
[{invariant b=old(b) tmp=0 prod=(old(a)-a)*b%256}
  >[->+>+<<]>>[-<<+>>]<<<-
]
{ensures p=M a=0 b=old(b) prod=old(a)*old(b)%256 tmp=0}
```

#### Loops that move the pointer

When the pointer moves by an amount that depends on the data, as in a scan `[>]` or a
loop over a string, `smt` switches to its array method: the tape is one unknown
array and the pointer an unknown position.

- A plain scan, `[>]`, `[<]`, `[>>>]` and the like, needs no invariant: the pointer
  stops at the first zero cell along the way.
- Any other such loop needs an `{invariant ...}` with `decreases`. Range conditions
  with expression ends say what holds up to the pointer.

```bf
// Clear a zero-terminated string at S.
{requires mark S modifies @S:next0(S)}
[{invariant p>=S p<=old(next0(S)) @S:p-1=0 decreases old(next0(S))-p}
  [-]>
]
{ensures p=old(next0(S)) @S:p-1=0}
```

The invariant says that before each pass the pointer is inside the string and
everything from S up to it is 0. It need not say that the rest of the string is
untouched: each pass writes only the cell it starts on, so prove knows that the cells
from the pointer on still hold their old values, terminator included. Change the
body to `[-]>>` and prove reports that one pass may break `p<=old(next0(S))`.

A range whose length depends on the input, like `@S:next0(S)`, cannot be tried
input by input, so such contracts use only `smt`. The array method's conditions are
quantified formulas, which take the solver longer (a fraction of a second for the
examples, more for complex invariants); when it gives up, prove says so. A failure shows a counterexample: the inputs, and
for a loop the cells at the start of the pass that breaks the invariant. A failed
invariant may mean the code is wrong, or that the invariant says too little.

The solver reasons from what the invariants and inner contracts say, so when they say
too little it can name inputs that in fact pass. prove runs every counterexample the
solver finds before it reports a failure, and when it passes, also the cell values at
the point where the condition fails, taken as inputs. With `--method smt` it then runs
every input when they fit in `--max-cases`. A real failure, such as a loop that never
finishes for some input, is reported with that input. If every input passes, the
contract is not proved (exit 6) and the message says the invariants say too little; if
not all were run, it names both causes. With `auto`, running every input decides it
when they fit in `--max-cases`.

#### Contracts inside contracts

A contract inside another one is proved on its own, and the outer proof with `smt`
uses it in place of its code: the inner `requires` must hold where it starts, and
afterwards the outer proof knows only what the inner `ensures` says about the cells it
may change (its `modifies`, or every cell it names). So each part can use the method
that suits it: below, the divmods are proved by running all their inputs, and the
outer contract by the solver.

```bf
{layout D: n=0 ones=3 tens=7 hundreds=8}
{requires mark D @D+1:D+10=0 modifies @D:D+10}
>>++++++++++<<
{requires p=D @D+1=0 @D+2=10 @D+3:D+6=0 modifies @D:D+4}
[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]   // divmod n by 10
{ensures p=D @D=0 @D+1=old(@D) @D+4=old(@D)/10 @D+3=old(@D)%10 @D+2=10-@D+3}
...
{ensures p=D ones=old(n)%10 tens=old(n)/10%10 hundreds=old(n)/100}
```

```
$ bfdev prove examples/contracts/digits.bf
digits.bf:9:1 {requires mark D @D+1:D+10=0 modifies @D:D+10}
  proved: an SMT solver showed all 21 conditions for every input, using the contracts at 11:1, 15:1 for the code they cover (37ms)
digits.bf:11:1 {requires p=D @D+1=0 @D+2=10 @D+3:D+6=0 modifies @D:D+4}
  proved: ran all 256 inputs that satisfy the requires (7ms)
digits.bf:15:1 {requires p=D+4 @D+5=0 @D+6=10 @D+7:D+10=0 @D+4<=25 modifies @D+4:D+8}
  proved: ran all 26 inputs that satisfy the requires (0ms)
3 contract(s): 3 proved, 0 failed, 0 not proved
```

- An inner contract's `ensures` must say where the pointer ends (`p=D`), so the outer
  proof knows where to go on.
- `p=D` in a `requires` also tells prove where a mark set before the contract is, so
  the inner contract can be proved on its own with the outer contract's names.
- An outer proof counts only if the inner contracts it used are proved too. With
  `--line N`, prove also proves the contracts that one uses; if one is not proved, the
  outer one is reported as not proved.
- `exhaustive` runs the inner code as it is, checking the inner contract on the way.

BF has no functions, so a routine used twice is written twice. prove notices when a
contract has exactly the same code and annotations as one it has already proved in
the file, and reuses that result instead of proving it again:

```
sort.bf:22:5 {requires mark C @C+2:C+5=0 modifies @C:C+5}
  proved: the same code and contract as 499:5, proved there (0ms)
```

prove also remembers each proved contract between runs, so after an edit only the
contracts whose code or annotations changed (and the ones around them) are proved
again. A proof counts as the same when the contract's code and annotations, what its
names and marks stand for, the cell settings, the method and the bfdev build are all
unchanged; moving the contract around the file does not matter. Proofs are kept in
`$BFDEV_CACHE`, else `~/.cache/bfdev/proofs`. `--no-cache` proves everything again,
and `BFDEV_CACHE=off` turns remembering off. Failures and undecided contracts are
never remembered.

`exhaustive` runs the code on the same optimized interpreter as `bfdev run` when it
can tell that the code stays inside the cells the contract names: either every loop
ends where it started, or the contract names one unbroken range of cells, which each
operation is checked against. An input that fails is run again one command at a time
for the exact message. Other contracts are run one command at a time throughout.

`next0` assumes what holds on a real tape: there is always a zero cell further right,
because cells past the ones in use are 0. The cells on the way must still be ones the
contract names. `prev0` and left scans assume the same to the left, like other
contracts that start at a mark.

Values in conditions are integers, as at run time, so write `% 256` where a cell
wraps. A contract that starts at a mark is proved for any position of the mark (it
assumes the tape reaches as far left as the code moves); one whose `requires` says
`p=7` starts at cell 7, and may use fixed cells like `@3`.

Options: `--method`, `--line N` (only the contract on that line), `--max-cases`,
`--max-steps` (per input), `--timeout` (seconds of exhaustive search per contract,
default 60), `--solver "CMD"` (default `z3 -in -t:20000`, or `$BFDEV_SOLVER`),
`--emit-smt DIR` (write the solver scripts), `--no-cache`, `--cells`, `--overflow`. prove does not
handle `,` inside a contract yet, nor `steps`, `out`, `read` or `last` with `smt`.

Install z3 with `pip install z3-solver` (any OS) or `brew install z3` (macOS), or
download a release from [Z3Prover/z3](https://github.com/Z3Prover/z3/releases); bfdev
runs the `z3` command on the PATH. Only `--method smt` needs it. Use a recent z3: the
tests are written against z3 5.5, and older versions, such as the 4.13 that
`apt install z3` gives on some Linux distributions, give up on more conditions, so
some contracts end as "not proved" instead of proved.

#### Suggesting invariants

Finding a loop invariant is often the hard part of a proof. `bfdev suggest FILE`
looks at each loop inside a contract that has no `{invariant}`, when the contract
does not prove without one, and prints an invariant with which it does:

```
$ bfdev suggest multiply.bf
multiply.bf:9:1 loop in the contract at line 8
  {invariant b=old(b) tmp=0 prod=(old(a)-a)*old(b)%256}
  the contract proves with it (80 sampled inputs) (0.9s)
```

It runs about 80 inputs that satisfy the `requires` and records the cells each time
the loop condition is tested. From those it learns candidate conditions: constants,
sums and differences (exact, or `% 256`, or `% 65536` for `xl+256*xh` pairs), `min`
and `max` of cells and of what has been counted down so far (`old(x)-x`), and 0/1
cells that equal a comparison. It adds simple templates and the `ensures` with each
`old(x)` replaced by `old(x)-x`. Candidates that a sampled input breaks are dropped;
then the solver drops, one at a time, those that one pass of the loop may break,
until the contract proves (or nothing is left). Last, each condition the proof does
not need is dropped, so what is printed is short.

The file is not changed: paste the invariant after the loop's `[`, read it, and run
`bfdev prove`. A suggestion is a proof, not a guess: the contract was proved with it.
It may say things differently from how you would, like `f=(old(ah)<ah)` for a
borrow flag.

`--line N` limits it to the contract whose `requires` is on that line, or to the loop
whose `[` is (then an invariant already there is replaced, and its `decreases` is
kept). `--timeout` is seconds per loop (default 300). Exit code 0 when every loop
got an invariant, 6 otherwise.

For a loop that moves the pointer, the samples are strings of random length (with
characters near the numbers in the `requires`) when the contract names a range up
to `next0`, and the candidates also say where the pointer is
(`p<=old(next0(S))`), which cells behind it are 0 (`@S:p-1=0`), which cells at a
fixed distance from it hold what (`@(p-5)<=1`), what the rest of the string still
satisfies (`@p:old(next0(S))-1<=57`), and, when the pointer only takes a few places,
what holds at each (`(p=B)<=(@(B+1)=1)`); a `decreases` comes from how the pointer
moves. These take longer (from under a minute to several), because the solver's
conditions for such loops are harder.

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
| `prove FILE...` | Proves each `{requires}`...`{ensures}` contract for every input (see [Contracts and proofs](#contracts-and-proofs)). |
| `suggest FILE` | Suggests `{invariant}`s with which loops in contracts prove (see [Suggesting invariants](#suggesting-invariants)). |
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
| 4 | a test failed, or `prove` found a counterexample |
| 5 | the program does not parse (unmatched bracket, bad annotation), or `check` found errors |
| 6 | `prove` could not decide a contract (a loop without an invariant, no solver, a time limit) |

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
- Give small routines a `{requires}`/`{ensures}` contract and run `bfdev prove`. A
  routine with two or three input cells is proved by trying every input in about a
  second, and the frame rule reports any cell it touches that you did not plan for.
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

To release: set the new version in `Cargo.toml` and `.claude-plugin/plugin.json`,
merge, and push a tag `v<version>`. `.github/workflows/release.yml` tests, builds the
binaries for Linux, macOS and Windows, and creates the GitHub release that
`install.sh` downloads from. Then `cargo publish` puts it on crates.io.

`src/guide.md` is the text of `bfdev guide`, compiled into the binary; keep it in
step with this README. `skills/bfdev/` and `.claude-plugin/` make the repository a
Claude Code plugin; `claude plugin validate .` checks them.
