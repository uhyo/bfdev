# bfdev guide

bfdev is a command-line environment for writing Brainf*ck directly: you write the
eight commands, and bfdev runs, tests, debugs and proves them. This guide is what an
agent (or a person) needs before writing a program with it. `bfdev guide TOPIC`
prints one section (workflow, syntax, assertions, tests, debug, prove, pitfalls,
example); `bfdev COMMAND --help` lists every option, and the README is the full
reference.

## Workflow

1. Plan the memory layout before writing code, and write it down as `{layout ...}`
   at the top of the file. Most bugs in BF are a cell used for two things.
2. Write the program as small routines, one or a few lines each, with a `//`
   comment saying what each line does and where the pointer is.
3. After every edit run `bfdev check FILE`: unmatched brackets (with their
   position), annotation syntax, lints, and the statically known pointer.
4. Run it: `bfdev run FILE -i "input"`. Input is empty unless you give it.
5. Put tests in `NAME.bftest.toml` beside the program and run `bfdev test DIR`.
   Test single routines too, on a prepared tape.
6. When something is wrong, read the error dump (it has `line:col`, the next
   command, the loops it is in and a window of the tape), then stop the program
   where you need with `bfdev debug`.
7. Give routines a `{requires}`/`{ensures}` contract and run `bfdev prove FILE`:
   it checks the routine for every input, not just the ones you tested.

Every command is non-interactive and deterministic, and takes `--json`.
Exit codes: 0 ok, 1 runtime error (including a failed assertion), 2 bad command
line, 3 limit reached (steps, timeout, output), 4 test failed or proof found a
counterexample, 5 program does not parse, 6 proof could not decide.

## Syntax

A `.bf` file is plain BF plus a few extensions; `bfdev strip FILE` gives back
portable BF.

- `>*91`: the command repeated 91 times (`+*N`, `-*N`, `<*N`, `.*N` too).
- `// text`: a line comment. Write all prose after `//`.
- `#`: a marker. `debug` stops here; `run --dump-markers` prints the state here.
- `{p=3 c=0}`: an assertion, checked at run time.
- `{mark F}`: remember the pointer position as `F`, for code that moves.
- `{layout F: sum=0 carry=+1}`: names for cells relative to mark `F`;
  `{layout n=1 ch=2}` names fixed cells. Names show up in dumps and assertions.
- `{config cells=16 eof=keep}`: the program's semantics (`cells` 8/16/32,
  `overflow` wrap/error, `eof` zero/keep/max, `negative` error/allow, `timeout`,
  `max_steps`, `max_output`, `tape_limit`).
- `{nowrap}` ... `{wrap}`: `+` and `-` stop with an error instead of wrapping.
- `{requires ...}` ... `{ensures ...}`: a contract (see `bfdev guide prove`).
- `{invariant ...}` right after a loop's `[`: what holds at each loop test.

Defaults: 8-bit cells that wrap, `,` at end of input reads 0, moving left of
cell 0 is an error, 10 second timeout.

## Assertions

Inside `{...}`, comparisons separated by spaces or commas
(`= != < <= > >=`, joined with `&& || =>` and `!(...)` when needed).

- `p` the pointer, `c` the current cell, `@N` cell N, `@+N` / `@-N` relative to
  the pointer, `@F+N` relative to mark `F`, a `{layout}` name for its cell.
- `@(e)` the cell at position e; `next0(e)` / `prev0(e)` the first zero cell at or
  right / left of e; `min(a,b)`, `max(a,b)`; `+ - * / %` on integers.
- Ranges: `@F+1:F+8=0` says every cell in the range is 0.
- `steps` and `out` are the steps and output bytes so far.

Put `{p=N}` (or `{p=F+N}`) after anything that moves the pointer by an amount that
depends on data, such as `[<]`. `bfdev annotate FILE` prints the pointer position
known at the start and end of every line.

## Tests

```toml
# prog.bftest.toml; `program` is relative to this file
[[case]]
name = "reverses a word"
program = "rev.bf"
input = "stressed"
output = "desserts"

[[case]]
name = "divmod routine: 123 / 10"
code = "[->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]"
tape = [123, 0, 10]
expect_tape = [0, 123, 7, 3, 12, 0]
expect_ptr = 0

[[case]]
name = "one part of a program"
program = "prog.bf"
from = "// add the digits"     # first line of the part (text or a line number)
until = "// print"              # the line after it
marks = { F = 1 }
tape_at = { carry = 5, "F+3" = 9 }
expect_at = { carry = 0 }
```

Other keys: `input_bytes`, `input_file`, `output_bytes`, `output_file`, `ptr`,
`rest_zero`, `expect_read`, `expect_error` (e.g. `"assert_failed"`), `config`.
`bfdev test PATH... --filter TEXT` runs the cases whose name contains TEXT.

## Debug

Runs are deterministic, so there is no session: run again and ask for a later stop.

```sh
bfdev debug prog.bf -i 42 --break 12:5            # first time 12:5 is reached
bfdev debug prog.bf -i 42 --break 12:5 --hit 3    # third time
bfdev debug prog.bf -i 42 --break 12 --stops 5    # first five stops
bfdev debug prog.bf --when "@7>200"               # when a condition becomes true
bfdev debug prog.bf --until-step 1000000
bfdev debug prog.bf --break "add the digits"      # lines whose // comment has the text
```

A breakpoint on `[` stops when the loop is entered, not on each pass; put it on the
first command inside the loop for that. Also useful: `bfdev trace` (one line per
command, with `--lines` and `--limit`), `bfdev profile` (hottest loops and lines),
`--around N` / `--window A:B` to choose the cells shown, `--tape 5,0,3 --ptr 1` to
start from a prepared tape.

## Prove

A contract describes one routine. Write it around the code, in the same loop body:

```bf
{layout M: a=0 b=1 prod=2 tmp=3}
{requires mark M prod=0 tmp=0 modifies a prod}
[{invariant b=old(b) tmp=0 prod=(old(a)-a)*b%256}
  >[->+>+<<]>>[-<<+>>]<<<-
]
{ensures p=M a=0 b=old(b) prod=old(a)*old(b)%256 tmp=0}
```

- `requires`: what holds when the routine starts. A contract may start anywhere,
  so name its cells from a mark (`mark M` in the requires sets one) or fix the
  start with `p=N`.
- `ensures`: what holds when it ends; `old(e)` is e's value at the `requires`.
- `modifies` lists the cells it may change (ranges like `@S:next0(S)` work);
  `reads` lists cells it only looks at. Every other named cell must end unchanged.
- Contracts are checked on every `run` and `test`.

`bfdev prove FILE...` shows each contract holds for every allowed input, that the
code finishes, and that it touches no cell the contract does not name. With few
inputs it runs them all; otherwise it uses the z3 SMT solver. Install a recent z3
yourself with `pip install z3-solver` (any OS) or `brew install z3` (macOS); old
versions, such as 4.13 from some Linux package managers, prove less.

Simple loops (clear, move, multiply, `[>]` scans, loops that run a few passes) need
no invariant; other loops need `{invariant ...}`, and loops that move the pointer
also need `decreases e`.

If a loop has no invariant and the proof does not go through, `bfdev suggest FILE`
looks for one and prints an invariant with which the contract proves; paste it
after the loop's `[`. Proofs are cached between runs (`--no-cache` to skip).

A FAILED proof prints an input that breaks the contract. A frequent cause is the
frame rule: the routine reads a scratch cell the contract does not name. Add it to
the `requires` (for example `@D+6=0`) or to `modifies`.

## Pitfalls

- Punctuation in prose runs as code: `Hello, world.` executes `,` and `.`. Write
  prose after `//`. `check` warns about it, and about `{...}` inside a comment
  (which is ignored).
- Count long runs with `>*210` rather than by eye.
- After a loop like `[<]` the pointer position depends on data; assert it with
  `{p=...}` right after, so a wrong guess fails where it happens.
- In code that moves, put `{mark F}` at the top of the loop body and check the
  frame (`{p=F+2 @F+3:F+8=0}`): off-by-one moves are caught at once.
- Cells wrap at 256 by default; use `{nowrap}` around arithmetic that must not
  overflow, or `{config cells=16}`.
- A program that hangs stops at the 10 second timeout and shows which loop it was
  in. For long computations raise it with `--timeout` or `{config timeout=60}`.
- `prove` does not handle `,` inside a contract yet: read input before the routine.

## Example

```bf
// Print a digit 0..9 given as a cell: n becomes the character '0'+n.
{layout n=0 t=1}
{requires p=0 n<=9 t=0 modifies n}
>++++++[-<++++++++>]<     // n += 48
{ensures p=0 n=old(n)+48 t=0}
.
```

```sh
bfdev check digit.bf
bfdev run digit.bf --tape 7         # prints 7
bfdev prove digit.bf
```
