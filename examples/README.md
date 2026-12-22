# Examples

Worked BF programs written with bfdev, each in its own folder with a test file.
They show how to keep a large BF program checkable: a layout comment or
`{layout}` at the top, `{mark}` for frames that move, and assertions at the
invariants that matter. Run all of them with:

```sh
bfdev test examples
```

Most of the larger programs were written by AI agents while trying out bfdev;
their designs are explained in the header comment of each file.

## Small

| Program | What it does | Shows |
| --- | --- | --- |
| [hello](hello/hello.bf) | prints `Hello World!` | `{p=...}` and cell assertions after a setup loop |
| [rev](rev/rev.bf) | prints its input backwards | a scan loop and re-anchoring with `{p=0}` |
| [decimal](decimal/decimal.bf) | prints a byte in decimal | the classic divmod with a contract that `bfdev prove` checks for all 256 inputs |
| [contracts](contracts/) | divmod, multiply, max, the digits of a byte and string routines as proved routines | `{requires}`/`{ensures}` with `old` and `modifies`; an `{invariant}` for the SMT method; digits proves its outer contract with the solver using two divmod contracts proved by trying every input; strings proves loops that move the pointer (`bfdev prove examples/contracts/*.bf`) |
| [sum-buggy](sum-buggy/sum-buggy.bf) | adds two digits, with a planted bug | how a failed assertion points at the bug (see the main README) |

## Larger

| Program | What it does | Size | Shows |
| --- | --- | --- | --- |
| [brackets](brackets/brackets.bf) | checks that `()[]{}<>` are balanced | 662 commands, 18 assertions | a stack frame that moves with `{mark G}` and `{layout G: ...}`; `op+cl<=1` |
| [bigadd](bigadd/bigadd.bf) | adds two decimal numbers of any length | 1008 commands | 9-cell records, `{p=...}` after every scan |
| [sortnums](sortnums/sortnums.bf) | sorts up to 100 numbers 0..255 | 878 commands | counting sort with 256 bins and a breadcrumb trail |
| [rpn](rpn/rpn.bf) | RPN calculator, 16-bit | 618 commands, 11 assertions | a frame that shifts by one per push or pop; frame-wide `@F+2:F+8=0` checks |
| [infix](infix/infix.bf) | evaluates `2+3*(4-1)` with precedence and parentheses, 16-bit | 873 commands, 28 assertions | one 17-cell frame per parenthesis level; `p%17` checks; flag invariants like `fD*fO=0` |
| [factorial](factorial/factorial.bf) | prints n! for n ≤ 60 (82 digits) | 744 commands, 31 assertions | a little-endian digit list walked by a mark; `{z=r+q*10 dv+r=10}` after each divmod |
| [primes](primes/primes.bf) | sieve of Eratosthenes up to 2000, 16-bit | 2268 commands, 31 assertions | integer square root with `{r+L*L=n}`; a walker that jumps p records at a time |
| [wordsort](wordsort/wordsort.bf) | sorts up to 40 words in dictionary order | 2213 commands, 48 assertions | 119-cell records, every long run checked by `{p=S+120}`-style assertions |
| [bfi](bfi/bfi.bf) | a Brainf*ck interpreter in Brainf*ck | 1132 commands | code and data on one tape; it can run a copy of itself |
| [crc32](crc32/crc32.bf) | CRC-32 of the input (bytes 1..255), as zlib computes it | 721 commands, 23 assertions | a 32-bit register as 32 parity cells that slides right instead of shifting |
| [life](life/life.bf) | Conway's Game of Life on a torus, up to 40x40 | 11190 commands, 80 assertions | a 2D grid with fixed strides written with `>*210`; region tests of each phase |
| [pi](pi/pi.bf) | the first N ≤ 300 digits of pi (spigot) | 7885 commands, 82 assertions | 6-digit decimal numbers in 91-cell records; `{p%91=50}` alignment checks |
| [stackvm](stackvm/stackvm.bf) | an interpreter for a small stack language with loops and variables, 16-bit | 9431 commands, 179 assertions | code and data on one tape with a 27-cell frame; a 48-level instruction switch |

## Adding an example

Put the program and a `NAME.bftest.toml` in a new folder, make `bfdev check`
report no errors or warnings, and add a row above. Tests of single routines are
welcome: pick the routine's lines with `from`/`until` and give it a prepared tape
(`marks`, `tape_at`, `expect_at`), as factorial and primes do.
