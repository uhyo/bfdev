---
name: bfdev
description: Write, run, test, debug and prove Brainf*ck programs with the bfdev command-line tool. Use when writing or fixing BF code (.bf files), bfdev test files (.bftest.toml), or {requires}/{ensures} contracts to prove with bfdev.
---

# bfdev

bfdev runs, tests, debugs and proves Brainf*ck written by hand. Its handbook is
built into the binary, so it always matches the installed version.

1. Check that it is installed: `bfdev --version`. If it is not, install it with
   `curl -fsSL https://raw.githubusercontent.com/uhyo/bfdev/master/install.sh | sh`
   (Linux, macOS) or `cargo install bfdev`, after asking the user.
2. Before writing a program, read the handbook: `bfdev guide`. It is short. For
   one part later, `bfdev guide TOPIC` (workflow, syntax, assertions, tests, debug,
   prove, pitfalls, example).
3. Work in this loop:
   - plan the memory layout first and write it as `{layout ...}` at the top;
   - after every edit, `bfdev check FILE`;
   - run with `bfdev run FILE -i "input"`;
   - keep tests in `NAME.bftest.toml` and run `bfdev test DIR`;
   - when something is wrong, read the error dump and use `bfdev debug` to stop
     where you need, instead of guessing;
   - give routines contracts and run `bfdev prove FILE`; when a loop needs an
     invariant, `bfdev suggest FILE` can find one.
4. Add `--json` to any command when you want to parse its output. Exit codes:
   0 ok, 1 runtime error, 2 bad command line, 3 limit reached, 4 test failed or
   counterexample, 5 does not parse, 6 not proved.

Proofs with the SMT method need a recent z3 on the PATH: `pip install z3-solver`
(any OS) or `brew install z3` (macOS). Old versions, such as 4.13 from some Linux
package managers, prove less. Without z3, small contracts still prove by running
every input.
