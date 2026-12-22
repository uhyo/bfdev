#!/usr/bin/env python3
"""Writes site/index.html: python3 scripts/site.py

The page is static. Code samples and terminal output are kept here as text (copied
from real bfdev runs) and highlighted at build time, so the page needs no script
apart from the Copy buttons. When the output of bfdev changes, update the samples
here and run this again.
"""
import html
import re
import sys

OUT = sys.argv[1] if len(sys.argv) > 1 else "site/index.html"


def bf(src):
    """Highlight BF source with bfdev annotations."""
    out = []
    for line in src.split("\n"):
        i = line.find("//")
        code, com = (line, "") if i < 0 else (line[:i], line[i:])
        parts = re.split(r"(\{[^}]*\})", code)
        h = ""
        for p in parts:
            if p.startswith("{"):
                h += f'<span class="an">{html.escape(p)}</span>'
                continue
            for ch in p:
                e = html.escape(ch)
                cls = {"+": "ad", "-": "ad", "<": "mv", ">": "mv", "[": "lp", "]": "lp", ".": "io", ",": "io"}.get(ch)
                if ch == "*":
                    cls = "ad"
                h += f'<span class="{cls}">{e}</span>' if cls else e
        if com:
            h += f'<span class="cm">{html.escape(com)}</span>'
        out.append(h)
    return "\n".join(out)


def term(src):
    """Highlight terminal output: $ commands, errors, ok lines."""
    out = []
    for line in src.split("\n"):
        e = html.escape(line)
        if line.startswith("$ "):
            e = f'<span class="pr">$</span> <span class="cmd">{html.escape(line[2:])}</span>'
        elif re.search(r"error(\[|:)| failed", line):
            e = re.sub(r"(error(\[[a-z-]+\])?:?)", r'<span class="er">\1</span>', e, count=1)
        elif line.startswith("ok "):
            e = '<span class="ok">ok</span>' + e[2:]
        elif line.startswith("  FAILED:"):
            e = '  <span class="er">FAILED:</span>' + e[9:]
        elif line.startswith("  proved:"):
            e = '  <span class="ok">proved:</span>' + e[9:]
        elif line.startswith("=="):
            e = f'<span class="hd">{e}</span>'
        e = re.sub(r"(\[@-?\d+=[^\]]+\])", r'<span class="cur">\1</span>', e)
        out.append(e)
    return "\n".join(out)


def annot(src):
    """`bfdev annotate` output: the command, then gutter | highlighted source."""
    lines = src.split("\n")
    out = [term(lines[0])]
    for line in lines[1:]:
        g, _, code = line.partition("|")
        out.append(f'<span class="cm">{html.escape(g)}|</span>{bf(code)}')
    return "\n".join(out)


def toml(src):
    out = []
    for line in src.split("\n"):
        e = html.escape(line)
        if line.startswith("#"):
            e = f'<span class="cm">{e}</span>'
        elif line.startswith("[["):
            e = f'<span class="lp">{e}</span>'
        else:
            e = re.sub(r"^([a-z_]+)( =)", r'<span class="mv">\1</span>\2', e)
            e = re.sub(r"(&quot;[^&]*&quot;)", r'<span class="io">\1</span>', e)
        out.append(e)
    return "\n".join(out)


HERO_TERM = """$ bfdev check digits.bf
digits.bf:7:3: error[pointer-mismatch]: annotation says p=F+2, but the pointer is statically at F+3 here (+1 off)
digits.bf: 1 error(s), 0 warning(s); 28 commands, 2 loops (max depth 2), 3 assertions"""

HERO_SRC = """{layout F: ch=0 tmp=1}
,[                      // one digit per iteration
  {mark F}
  >++++++[-<-------->]  // ch = ch - 48
  <{ch<10 tmp=0}
  >>>                   // next frame: should be F+2
  {p=F+2}
,]"""

RUN_TERM = """$ bfdev run sum-buggy.bf -i 34
== error at sum-buggy.bf:7:1 (step 70)
error: assertion {p=2 @1<10} failed: `@1<10`: left side is 12; @1=12
    7 | {p=2 @1<10}             // @1 should now be a number 0..9
      | ^ next: {assert}
ptr=2 cell=0
tape: @0=51 @1=12 [@2=0] @3=0 @4=0 @5=0 @6=0 @7=0 @8=0
input: 2 of 2 bytes read, last byte read "4"
output: 0 bytes: \"\""""

ANNOTATE_TERM = """$ bfdev annotate decimal.bf
    7 p=0   | ,                                   // @0 = n
    8 p=0   | >>++++++++++<<                      // @2 = 10
   11 p=0   | {requires p=0 @1=0 @2=10 @3:6=0 modifies @0:4}
   12 p=0..?| [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]
   13 p=?..0| {ensures p=0 @0=0 @1=old(@0) @4=old(@0)/10 @3=old(@0)%10 @2=10-@3}
   14 p=0..4| >>>>                                // p=4: n/10"""

MAX_SRC = """{layout F: x=0 y=1 r=2 f=3}
{requires mark F r=0 f=0 modifies x y r f}
[{invariant r=old(x)-x f=0 y=max(old(y)-r,0)}
  -                   // x - 1
  >>+<<               // r + 1
  >[->>+<<]>>         // move y to f
  [-[-<<+>>]]         // if f: drop one, move the rest back
  <<<
]
>[->+<]<              // r + what is left of y
{ensures p=F x=0 y=0 f=0 r=max(old(x),old(y))}"""

MAX_TERM = """$ bfdev prove max.bf
max.bf:2:1 {requires mark F r=0 f=0 modifies x y r f}
  proved: an SMT solver showed all 12 conditions for every input (55ms)
$ bfdev prove max-bad.bf      # the last loop deleted
max-bad.bf:2:1 {requires mark F r=0 f=0 modifies x y r f}
  FAILED: the ensures may fail: `y=0`; for example with inputs x=3 y=253 (49ms)
  at 10:1: {ensures p=F x=0 y=0 f=0 r=max(old(x),old(y))}
  cells at that point: x=0 y=250 r=3 f=0"""

CLEAR_SRC = """// Clear a zero-terminated string at S, however long it is.
{requires mark S modifies @S:next0(S)}
[{invariant p>=S p<=old(next0(S)) @S:p-1=0 decreases old(next0(S))-p}
  [-]>                // clear this character and step right
]
{ensures p=old(next0(S)) @S:p-1=0}"""

CLEAR_TERM = """$ bfdev prove clear.bf
clear.bf:2:1 {requires mark S modifies @S:next0(S)}
  proved: an SMT solver showed all 16 conditions for every input (166ms)
$ bfdev prove clear-bad.bf    # the body steps two cells: [-]>>
clear-bad.bf:2:1 {requires mark S modifies @S:next0(S)}
  FAILED: one pass of the loop at 3:1 may break the invariant `p<=old(next0(S))` (127ms)
  at 3:2: [{invariant p>=S p<=old(next0(S)) @S:p-1=0 decreases old(next0(S))-p}"""

DIVMOD_TERM = """$ bfdev prove divmod.bf
divmod.bf:9:1 {requires mark D d>=1 @D+1=0 @D+3:D+6=0 modifies @D:D+4}
  FAILED: fails for 255 of 65,280 inputs; first: n=1 d=1:
  touches @D-3, which the contract does not name (add it to the requires, or to modifies) (1.0s)
  at 10:33: [->+>-[>+>>]>[+[-<+>]>+>>]<<<<<<]"""

TEST_TOML = """# Run one part of factorial.bf on a prepared tape
[[case]]
name = "norm: a = 128 with cy = 5 gives a = 8, cy = 17"
program = "factorial.bf"
from = "at a: normalize once more"
until = "// d = a"
marks = { F = 1 }
ptr = 2
tape_at = { cy = 5, a = 128 }
expect_at = { cy = 17, a = 8 }"""

TEST_TERM = """$ bfdev test examples/factorial
ok   factorial.bftest.toml :: 60! (82 digits) (18487190 steps, 23 ms)
ok   factorial.bftest.toml :: mul: 999 x 60 = 59940 (largest multiplier, carry of 59) (118422 steps, 0 ms)
ok   factorial.bftest.toml :: norm: a = 128 with cy = 5 gives a = 8, cy = 17 (3748 steps, 0 ms)

17 passed, 0 failed"""

DEBUG_TERM = """$ bfdev debug factorial.bf -i 5 --break "multiply walk" --hit 3
== breakpoint at factorial.bf:72:3 (step 4211) [multiply walk]
   72 |   [                                 // multiply walk: one record per iteration
      |   ^ next: [
in loop [ at 66:1  // outer loop: multiply the number by m = n
ptr=22 cell=1
marks: F=32 G=42
tape: @18=0 @19=0 @20=3 @21=0 [@22=1] @23=0 @24=0 @25=0 @26=0"""

PROFILE_TERM = """$ bfdev profile life.bf --input-file rand40x40_200.txt
halt: 251587702 steps

hottest loops (self = excluding nested loops; total = including them):
          self              total          entries   location
      44438864  17.7%    84862824  33.7%      1744   189:7  // in: one generation per iteration
      40501620  16.1%    78737940  31.3%      1620   210:7  // 3b VFOLD down
      40423960  16.1%    40423960  16.1%     69760   189:21"""

JSON_SAMPLE = """$ bfdev --json run sum-buggy.bf -i 34
{
  "status": "error",
  "steps": 70,
  "error": {
    "kind": "assert_failed",
    "failed": "@1<10",
    "actual": 12,
    "message": "assertion {p=2 @1<10} failed: `@1<10`: left side is 12; @1=12"
  },
  ...
}"""

MARK_SRC = """{layout F: second=-2 top=-1 flag=0 digit=+1 tmp=+2}
+[                      // main loop, one token per iteration
  {mark F}              // the frame starts at the flag cell
  ...
  >>{p=F+2 @F+3:F+8=0}  // checked against this iteration's F
  ...
  <{p=F+1}              // the frame moved one cell right
]"""

EXAMPLES = [
    # name, what, commands, tests, assertions, contracts proved
    ("life", "Conway's Game of Life on a torus, up to 40×40", 11190, 61, 80, 0),
    ("stackvm", "an interpreter for a small stack language with loops and variables", 9431, 52, 179, 0),
    ("pi", "the first 300 digits of π, by a spigot algorithm", 7885, 32, 82, 0),
    ("gcd16", "GCD of two 16-bit numbers, on a proved 16-bit library", 3004, 34, 77, 44),
    ("bubblesort", "sorts up to 8 bytes, proved sorted and a permutation of the input", 2906, 19, 215, 81),
    ("primes", "sieve of Eratosthenes up to 2000", 2268, 23, 32, 0),
    ("wordsort", "sorts up to 40 words in dictionary order", 2213, 22, 49, 0),
    ("hexnums", "prints each decimal number of the input in hex", 1220, 23, 28, 12),
    ("bfi", "a Brainf*ck interpreter written in Brainf*ck", 1132, 21, 4, 0),
    ("bigadd", "adds two decimal numbers of any length", 1008, 23, 11, 0),
    ("sortnums", "counting sort of up to 100 numbers", 878, 18, 16, 0),
    ("infix", "evaluates 2+3*(4-1) with precedence and parentheses", 873, 31, 28, 0),
    ("factorial", "n! for n ≤ 60, all 82 digits", 744, 17, 31, 0),
    ("crc32", "CRC-32 of the input, as zlib computes it", 721, 29, 23, 0),
    ("brackets", "checks that ()[]{}<> are balanced", 662, 17, 18, 0),
    ("rpn", "a 16-bit RPN calculator", 618, 18, 13, 0),
    ("decimal", "prints a byte in decimal", 315, 6, 3, 1),
    ("hello", "prints Hello World!", 106, 1, 2, 0),
]

FEATURES = [
    ("Assertions that read like the code's own comments",
     "Write <code>{p=3 c&lt;10}</code> where you know the pointer and the cell. Expressions, ranges and named cells are allowed: <code>{@1=@4*10+@3}</code>, <code>{@F+1:F+8=0}</code>, <code>{digit&lt;10}</code>. They run on every pass and stop at the first one that fails, with the cells it read."),
    ("Frames that move, checked before you run",
     "<code>{mark F}</code> names a frame, <code>{layout F: ...}</code> names its cells, and <code>check</code> follows the pointer from the mark, so a miscounted <code>&gt;</code> is an error before the program ever runs."),
    ("Tests for whole programs and for single routines",
     "A <code>.bftest.toml</code> file holds cases with input, expected output and expected cells. <code>from</code> and <code>until</code> run one routine of the real program on a prepared tape, so the tests keep up when the code changes."),
    ("Debugging without a session",
     "Runs are deterministic, so <code>debug</code> stops where you ask: a line, a comment's text, the third hit, step 1,000,000, or the moment <code>@7&gt;200</code> becomes true. Each stop prints the source line, the loops you are in and the tape."),
]


def page():
    ex_max = max(e[2] for e in EXAMPLES)
    ex_rows = "\n".join(
        f'<li><a href="https://github.com/uhyo/bfdev/tree/master/examples/{n}"><b>{n}</b></a>'
        f'<span class="what">{html.escape(w)}{f" <em class=pv>{k} proved</em>" if k else ""}</span>'
        f'<span class="bar"><i style="width:{max(1.5, c / ex_max * 100):.1f}%"></i></span>'
        f'<span class="num">{c:,}</span><span class="tests">{t} tests</span></li>'
        for n, w, c, t, a, k in EXAMPLES
    )
    feats = "\n".join(f"<div><h3>{h}</h3><p>{p}</p></div>" for h, p in FEATURES)
    total_tests = 457
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>bfdev</title>
<meta name="claude:search" content="The home page of bfdev, a command-line development environment for writing, checking, testing and debugging Brainf*ck programs directly. A dark developer-tool landing page with terminal windows showing real output, a feature tour, a chart of example program sizes and a quick start.">
<meta name="description" content="A development environment for writing real programs directly in Brainf*ck: static checks, assertions, tests, a debugger, a fast interpreter, and proofs that routines work for every input. Built for AI agents and people.">
<link rel="canonical" href="https://uhyo.github.io/bfdev/">
<meta property="og:type" content="website">
<meta property="og:site_name" content="bfdev">
<meta property="og:title" content="bfdev: write real programs in Brainf*ck, and prove they work">
<meta property="og:description" content="A development environment for writing real programs directly in Brainf*ck: static checks, assertions, tests, a debugger, a fast interpreter, and proofs that routines work for every input. Built for AI agents and people.">
<meta property="og:url" content="https://uhyo.github.io/bfdev/">
<meta property="og:image" content="https://uhyo.github.io/bfdev/og.png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="bfdev: Write real programs in Brainf*ck. Prove they work. With the eight BF commands drawn as tiles.">
<meta name="twitter:card" content="summary_large_image">
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 30 30'%3E%3Crect width='30' height='30' rx='7' fill='%23ff7158'/%3E%3Cpath d='M10 8H7v14h3M20 8h3v14h-3M15 11v8M11 15h8' fill='none' stroke='%231a0a06' stroke-width='2.4' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Geist:wght@400;500;600;700&family=Geist+Mono:wght@400;500&display=swap" rel="stylesheet">
<style>
:root{{color-scheme:dark;--bg:#0e1116;--panel:#151a21;--line:#252c36;--ink:#e8ecf1;--mute:#9aa4b2;--dim:#6b7685;--acc:#ff7158;--sky:#7cc4ff;--sun:#f2cc60;--sea:#5fd3b5;--lil:#c9a7ff}}
*{{box-sizing:border-box;min-width:0}}
html{{scroll-padding-top:72px;scroll-behavior:smooth}}
body{{margin:0;background:var(--bg);color:var(--ink);font:16px/1.6 Geist,ui-sans-serif,system-ui,sans-serif;overflow-x:clip}}
a{{color:inherit}}
code,pre,.mono{{font-family:"Geist Mono",ui-monospace,SFMono-Regular,Menlo,monospace}}
code{{font-size:.9em;background:#1c222b;border:1px solid var(--line);border-radius:5px;padding:.05em .35em;overflow-wrap:anywhere}}
.band{{padding-block:clamp(40px,6vw,96px);padding-inline:max(5vw,16px)}}
.wrap{{max-width:1240px;margin:0 auto}}
nav{{position:sticky;top:0;z-index:5;background:rgba(14,17,22,.85);backdrop-filter:blur(10px);border-bottom:1px solid var(--line);padding:12px max(5vw,16px)}}
nav .wrap{{display:flex;align-items:center;gap:24px;flex-wrap:wrap}}
.logo{{display:flex;align-items:center;gap:10px;font-weight:700;font-size:19px;text-decoration:none}}
.logo svg{{flex:none}}
nav .links{{display:flex;gap:20px;margin-left:auto;flex-wrap:wrap;font-size:15px;color:var(--mute)}}
nav .links a{{text-decoration:none}}nav .links a:hover{{color:var(--ink)}}
h1{{font-size:clamp(38px,5.2vw,64px);line-height:1.04;letter-spacing:-.025em;margin:0 0 20px;font-weight:700}}
h2{{font-size:clamp(28px,3.4vw,42px);line-height:1.08;letter-spacing:-.02em;margin:0 0 14px;font-weight:700}}
h3{{font-size:19px;margin:0 0 8px;font-weight:600}}
.lead{{font-size:clamp(17px,1.5vw,20px);color:var(--mute);max-width:36em;margin:0 0 28px}}
.hero{{display:grid;grid-template-columns:minmax(0,5fr) minmax(0,7fr);gap:clamp(24px,4vw,56px);align-items:center}}
.btns{{display:flex;gap:12px;flex-wrap:wrap}}
.btn{{display:inline-flex;align-items:center;min-height:46px;padding:0 20px;border-radius:10px;font-weight:600;text-decoration:none;border:1px solid var(--line)}}
.btn.p{{background:var(--acc);color:#1a0a06;border-color:var(--acc)}}
.btn:hover{{filter:brightness(1.1)}}
.btn:focus-visible,button:focus-visible,a:focus-visible{{outline:2px solid var(--sky);outline-offset:2px}}
.glyphs{{margin-top:32px;display:grid;grid-template-columns:repeat(8,minmax(0,40px));gap:6px;container-type:inline-size;font:500 20px "Geist Mono",monospace}}
.glyphs span{{aspect-ratio:1;display:grid;place-items:center;border:1px solid var(--line);border-radius:8px;background:var(--panel);font-size:min(20px,calc((100cqi - 42px)/16))}}
.win{{background:var(--panel);border:1px solid var(--line);border-radius:14px;overflow:hidden;box-shadow:0 30px 80px -30px rgba(0,0,0,.7),0 0 0 1px rgba(255,255,255,.02) inset}}
.bar3{{display:flex;align-items:center;gap:8px;padding:11px 14px;border-bottom:1px solid var(--line);background:#12161c;font-size:13px;color:var(--dim)}}
.bar3 i{{width:11px;height:11px;border-radius:50%;background:#2a313b;display:block}}
.bar3 span{{margin-left:8px}}
.win pre{{margin:0;padding:16px 18px;font-size:13.5px;line-height:1.65;overflow-x:auto;white-space:pre}}
.win pre+pre{{border-top:1px solid var(--line)}}
.ad{{color:var(--acc)}}.mv{{color:var(--sky)}}.lp{{color:var(--sun)}}.io{{color:var(--sea)}}.an{{color:var(--lil)}}.cm{{color:var(--dim)}}
.pr{{color:var(--sea)}}.cmd{{color:var(--ink);font-weight:500}}.er{{color:var(--acc);font-weight:500}}.ok{{color:var(--sea)}}.hd{{color:var(--sun)}}.cur{{color:var(--bg);background:var(--sky);border-radius:3px}}
.split{{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:clamp(24px,4vw,56px);align-items:start}}
.split+.split{{margin-top:clamp(48px,6vw,88px)}}
.kicker{{color:var(--acc);font-weight:600;margin:0 0 10px;font-size:15px}}
.text p{{color:var(--mute);margin:0 0 14px;max-width:34em}}
.loop{{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:2px;margin-top:28px;background:var(--line);border:1px solid var(--line);border-radius:14px;overflow:hidden}}
.loop div{{background:var(--panel);padding:20px}}
.loop b{{display:block;font:500 15px "Geist Mono",monospace;color:var(--acc);margin-bottom:6px}}
.loop p{{margin:0;color:var(--mute);font-size:15px}}
.feats{{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:clamp(24px,3vw,44px) clamp(24px,4vw,64px);margin-top:36px}}
.feats p{{color:var(--mute);margin:0}}
.points{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,260px),1fr));gap:20px clamp(24px,3vw,40px);margin:28px 0 8px}}
.points p{{margin:0;padding-top:16px;border-top:2px solid var(--sea)}}
.points b{{display:block;font-size:clamp(18px,1.6vw,21px);line-height:1.35;letter-spacing:-.01em;font-weight:600;color:var(--ink);margin-bottom:8px}}
.points span{{display:block;color:var(--mute);font-size:15px}}
#speed .points{{grid-template-columns:minmax(0,1fr)}}
.note{{color:var(--dim);font-size:13px}}
.pv{{font-style:normal;font:500 12px "Geist Mono",monospace;color:var(--sea);border:1px solid rgba(95,211,181,.4);border-radius:999px;padding:1px 8px;margin-left:6px;white-space:nowrap}}
.engines{{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:2px;margin-top:clamp(40px,5vw,72px);background:var(--line);border:1px solid var(--line);border-radius:14px;overflow:hidden}}
.engines div{{background:var(--panel);padding:22px}}
.engines b{{display:block;font:500 15px "Geist Mono",monospace;color:var(--sea);margin-bottom:6px}}
.engines p{{margin:0;color:var(--mute);font-size:15px}}
.alt{{background:#11151b;border-block:1px solid var(--line)}}
.ex{{list-style:none;margin:28px 0 0;padding:0;display:grid;gap:2px}}
.ex li{{display:grid;grid-template-columns:110px minmax(0,1.4fr) minmax(0,1fr) 70px 80px;gap:16px;align-items:center;padding:10px 0;border-bottom:1px solid var(--line)}}
.ex a{{text-decoration:none;font-family:"Geist Mono",monospace}}.ex a:hover b{{color:var(--acc)}}
.ex .what{{color:var(--mute);font-size:15px}}
.ex .bar{{height:10px;background:#1c222b;border-radius:5px;overflow:hidden}}
.ex .bar i{{display:block;height:100%;background:var(--acc);border-radius:5px}}
.ex .num{{text-align:right;font-family:"Geist Mono",monospace;font-size:14px}}
.ex .tests{{text-align:right;color:var(--dim);font-size:14px}}
.codes{{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px;margin-top:20px}}
.codes div{{border:1px solid var(--line);border-radius:10px;padding:12px 14px;background:var(--panel)}}
.codes b{{font:600 22px "Geist Mono",monospace;color:var(--acc);margin-right:8px}}
.codes span{{color:var(--mute);font-size:15px}}
.qs{{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:clamp(24px,4vw,56px)}}
.copy{{margin-left:auto;font:500 13px Geist,sans-serif;color:var(--mute);background:none;border:1px solid var(--line);border-radius:6px;min-height:30px;padding:0 10px;cursor:pointer}}
.copy:hover{{color:var(--ink)}}
footer{{border-top:1px solid var(--line);color:var(--dim);font-size:15px}}
footer .wrap{{display:flex;gap:24px;flex-wrap:wrap;justify-content:space-between}}
footer a{{color:var(--mute)}}
@media(max-width:980px){{.hero,.split,.qs{{grid-template-columns:minmax(0,1fr)}}.loop{{grid-template-columns:repeat(3,minmax(0,1fr))}}}}
@media(max-width:760px){{.feats,.codes,.engines{{grid-template-columns:minmax(0,1fr)}}.ex li{{grid-template-columns:minmax(0,1fr) 70px;row-gap:4px}}.ex .what{{grid-column:1/-1}}.ex .bar{{grid-column:1/-1;order:3}}.ex .tests{{display:none}}nav .links{{margin-left:0}}}}
@media(prefers-reduced-motion:reduce){{html{{scroll-behavior:auto}}}}
</style>
</head>
<body>
<nav><div class="wrap">
  <a class="logo" href="#top" aria-label="bfdev home"><svg width="30" height="30" viewBox="0 0 30 30" aria-hidden="true"><rect width="30" height="30" rx="7" fill="#ff7158"/><path d="M10 8H7v14h3M20 8h3v14h-3" fill="none" stroke="#1a0a06" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"/><path d="M15 11v8M11 15h8" stroke="#1a0a06" stroke-width="2.4" stroke-linecap="round"/></svg>bfdev</a>
  <div class="links"><a href="#how">How it works</a><a href="#verify">Proofs</a><a href="#features">Features</a><a href="#agents">For agents</a><a href="#examples">Examples</a><a href="#start">Quick start</a><a href="https://github.com/uhyo/bfdev">GitHub</a></div>
</div></nav>

<header class="band" id="top"><div class="wrap hero">
  <div>
    <h1>Write real programs in Brainf*ck. Prove they work.</h1>
    <p class="lead">bfdev checks, runs, tests and debugs the BF you write by hand, and proves its routines correct for every input. Name your cells, state what should be true, and let the tool tell you which <code>&gt;</code> was one too many.</p>
    <div class="btns"><a class="btn p" href="#start">Quick start</a><a class="btn" href="#verify">See a proof</a><a class="btn" href="https://github.com/uhyo/bfdev/blob/master/README.md">Read the reference</a></div>
    <div class="glyphs" aria-label="The eight commands of Brainf*ck"><span class="ad">+</span><span class="ad">-</span><span class="mv">&lt;</span><span class="mv">&gt;</span><span class="lp">[</span><span class="lp">]</span><span class="io">.</span><span class="io">,</span></div>
  </div>
  <div class="win" role="img" aria-label="A terminal: bfdev check reports a pointer that is one cell off in digits.bf">
    <div class="bar3"><i></i><i></i><i></i><span>digits.bf</span></div>
    <pre>{bf(HERO_SRC)}</pre>
    <pre>{term(HERO_TERM)}</pre>
  </div>
</div></header>

<section class="band alt" id="how"><div class="wrap">
  <h2>The same loop as any modern language</h2>
  <p class="lead">bfdev adds what it takes to keep hand-written BF right.</p>
  <div class="loop">
    <div><b>bfdev check</b><p>Brackets, annotations and the pointer position on every line, before anything runs.</p></div>
    <div><b>bfdev run</b><p>A fast interpreter that stops at the first failed assertion and shows the tape.</p></div>
    <div><b>bfdev test</b><p>Cases for whole programs and for single routines, in TOML next to the code.</p></div>
    <div><b>bfdev debug</b><p>Stop at a line, a comment, a step count or a condition, then look around.</p></div>
    <div><b>bfdev prove</b><p>Show that a routine's contract holds for every input, or get one that breaks it.</p></div>
  </div>
</div></section>

<section class="band" id="verify"><div class="wrap">
  <p class="kicker">Verification</p>
  <h2>Proved, not just tested</h2>
  <p class="lead">Put a contract on a routine, and <code>bfdev prove</code> shows that it holds for every input the contract allows.</p>
  <div class="points">
    <p><b>When a proof fails, you get the input that breaks it.</b><span>For a loop, also the cells at the start of the pass that breaks the invariant.</span></p>
    <p><b>A routine cannot quietly change cells its contract does not name.</b><span>prove checks what the routine leaves alone as well as what it computes.</span></p>
    <p><b>Prove a routine once, then build on it.</b><span>A larger proof uses the inner routine's contract in place of its code.</span></p>
  </div>
  <div class="split" style="margin-top:clamp(40px,5vw,72px)">
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>max.bf</span></div><pre>{bf(MAX_SRC)}</pre><pre>{term(MAX_TERM)}</pre></div>
    <div class="text">
      <p class="kicker">Contracts</p>
      <h2>Say what it does, then prove it</h2>
      <p><code>{{requires ...}}</code> and <code>{{ensures ...}}</code> go around a routine. <code>old(x)</code> is a cell's value on entry, <code>modifies</code> lists what may change, and a loop's <code>{{invariant ...}}</code> says what each pass keeps true.</p>
      <p>The z3 solver proves this routine for all 65,536 pairs of bytes at once. Delete the last loop and it answers with a counterexample, <code>x=3 y=253</code>, and the cells at the end.</p>
    </div>
  </div>
  <div class="split">
    <div class="text">
      <p class="kicker">Loops that move</p>
      <h2>Strings of any length</h2>
      <p><code>prove</code> treats the tape as one unknown array: <code>next0(S)</code> is the first zero cell from S, and <code>@S:p-1=0</code> says every cell from S up to the pointer is clear.</p>
      <p>Plain scans like <code>[&gt;]</code> need no invariant at all. Step two cells per pass by mistake and the loop can jump over the terminator, which the proof points out.</p>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>clear.bf</span></div><pre>{bf(CLEAR_SRC)}</pre><pre>{term(CLEAR_TERM)}</pre></div>
  </div>
  <div class="split">
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{term(DIVMOD_TERM)}</pre></div>
    <div class="text">
      <p class="kicker">Finds what descriptions leave out</p>
      <h2>The classic divmod has a catch</h2>
      <p>With 8-bit cells, small routines are proved by simply running every input: 65,280 of them in about a second, termination included. Here it showed that the well-known divmod breaks when dividing by 1, and that it reads a seventh cell that must be 0.</p>
      <p>Contracts inside contracts are proved once and then used as summaries, so a sort is proved from its compare-and-swap, and a GCD from a 16-bit library.</p>
    </div>
  </div>
  <div class="engines">
    <div><b>run · test</b><p>Every contract is also checked at run time, on each call, so tests and debugging use it as a precise assertion.</p></div>
    <div><b>prove --method exhaustive</b><p>Runs every input the requires allows. Complete for routines with a few free cells, and needs no invariant.</p></div>
    <div><b>prove --method smt</b><p>z3 checks every condition for all values at once, with invariants for loops and inner contracts as summaries.</p></div>
  </div>
</div></section>

<section class="band alt" id="features"><div class="wrap">
  <div class="split">
    <div class="text">
      <p class="kicker">Static checks</p>
      <h2>Know where the pointer is on every line</h2>
      <p><code>bfdev annotate</code> prints the source with the pointer position that the analysis can prove. After a scan loop the position is unknown, and an assertion such as <code>{{p=0}}</code> anchors it again.</p>
      <p>Inside moving frames the positions are counted from a mark: lines read <code>p=F+2</code> instead of <code>p=?</code>.</p>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{annot(ANNOTATE_TERM)}</pre></div>
  </div>
  <div class="split">
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>stack frame</span></div><pre>{bf(MARK_SRC)}</pre></div>
    <div class="text">
      <p class="kicker">Marks and layouts</p>
      <h2>Name the cells of frames that move</h2>
      <p><code>{{mark F}}</code> records where a frame is, and <code>{{layout F: ...}}</code> gives its cells names that show up in dumps and assertions.</p>
      <p>Several frames can share field names: write <code>F.top</code> and <code>K.top</code>.</p>
    </div>
  </div>
  <div class="split">
    <div class="text">
      <p class="kicker">Runtime assertions</p>
      <h2>Fail where the bug is, not where it shows</h2>
      <p>This program reads two digits and prints their sum. The assertion after the subtraction loop fails at once: the loop took 40 instead of 48, so the second digit is 12.</p>
      <p>The dump shows the annotation, the cells it read, the tape around the pointer, and how much input was read.</p>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{term(RUN_TERM)}</pre></div>
  </div>
  <div class="split">
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>factorial.bftest.toml</span></div><pre>{toml(TEST_TOML)}</pre><pre>{term(TEST_TERM)}</pre></div>
    <div class="text">
      <p class="kicker">Tests</p>
      <h2>Test one routine of the real program</h2>
      <p><code>from</code> and <code>until</code> pick lines of the program by their comments. The case runs just that part, with the program's own layout and settings, on cells you set by name.</p>
      <p>When the routine changes, the test runs the new code. Nothing to copy, nothing to keep in sync.</p>
    </div>
  </div>
  <div class="split">
    <div class="text">
      <p class="kicker">Debugging</p>
      <h2>Stop exactly where you want, every time</h2>
      <p>Runs are deterministic, so there is no session to drive. Ask for the third time a loop starts, the millionth step, or the moment a condition becomes true, and read the dump.</p>
      <p>Breakpoints can name a comment's text instead of a line number, so they survive edits.</p>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{term(DEBUG_TERM)}</pre></div>
  </div>
  <div class="feats">{feats}</div>
</div></section>

<section class="band" id="speed"><div class="wrap">
  <div class="split">
    <div class="text">
      <p class="kicker">Performance</p>
      <h2>Fast enough for billions of steps</h2>
      <p>The interpreter folds runs of commands and does clear, copy, multiply and scan loops in one go.</p>
      <div class="points">
        <p><b>Long programs run in seconds, not minutes.</b><span>Printing 300 digits of π takes over four billion steps and finishes in under two seconds on one core.</span></p>
        <p><b>Assertions can stay on for the whole run.</b><span>They are compiled before the program starts.</span></p>
        <p><b>Optimization never changes what you see.</b><span>Step counts and error positions match a one-command-at-a-time run, checked on hundreds of thousands of random programs.</span></p>
      </div>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{term(PROFILE_TERM)}</pre></div>
  </div>
</div></section>

<section class="band alt" id="agents"><div class="wrap">
  <div class="split">
    <div class="text">
      <p class="kicker">Built for AI agents</p>
      <h2>Nothing waits for a terminal</h2>
      <p>Every command is non-interactive and deterministic. Input is empty unless you give it, output is bounded by step, time and size limits, and every command has <code>--json</code> output where errors carry a line and column.</p>
      <p>An agent starts with <code>bfdev guide</code>, a short handbook built into the binary that always matches the installed version. Claude Code can install bfdev as a plugin whose skill does this. The full reference is <a href="https://github.com/uhyo/bfdev/blob/master/README.md">README.md</a>.</p>
      <div class="codes">
        <div><b>0</b><span>finished</span></div>
        <div><b>1</b><span>runtime error</span></div>
        <div><b>2</b><span>bad command line</span></div>
        <div><b>3</b><span>limit reached</span></div>
        <div><b>4</b><span>a test failed</span></div>
        <div><b>5</b><span>invalid program</span></div>
        <div><b>6</b><span>not proved</span></div>
      </div>
    </div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>terminal</span></div><pre>{term(JSON_SAMPLE)}</pre></div>
  </div>
</div></section>

<section class="band" id="examples"><div class="wrap">
  <h2>Programs written with it</h2>
  <p class="lead">Most of these were written by AI agents trying bfdev out, from a Game of Life on a torus to an interpreter for a stack language. Every one is in the repository with its tests: {total_tests} cases in all.</p>
  <ul class="ex">{ex_rows}</ul>
  <p class="note">Bars show the number of BF commands in each program. A green tag counts the contracts that <code>bfdev prove</code> proves.</p>
</div></section>

<section class="band alt" id="start"><div class="wrap">
  <h2>Quick start</h2>
  <p class="lead">bfdev is a single binary for Linux, macOS and Windows.</p>
  <div class="qs">
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>install</span><button class="copy" type="button" data-copy="b1">Copy</button></div><pre id="b1">curl -fsSL https://raw.githubusercontent.com/uhyo/bfdev/master/install.sh | sh
bfdev guide

# or, with Rust
cargo install bfdev</pre></div>
    <div class="win"><div class="bar3"><i></i><i></i><i></i><span>try the examples</span><button class="copy" type="button" data-copy="b2">Copy</button></div><pre id="b2">git clone https://github.com/uhyo/bfdev && cd bfdev
bfdev check examples/hello/hello.bf
bfdev run examples/pi/pi.bf -i 50
bfdev test examples
bfdev run examples/sum-buggy/sum-buggy.bf -i 34</pre></div>
  </div>
  <p class="note">On Windows, download the zip from <a href="https://github.com/uhyo/bfdev/releases">Releases</a>. Proofs with the SMT method need a recent z3: <code>pip install z3-solver</code> or <code>brew install z3</code>. Older versions, such as the 4.13 in some Linux package managers, prove less.</p>
</div></section>

<footer class="band"><div class="wrap">
  <span>bfdev · a development environment for Brainf*ck</span>
  <span><a href="https://github.com/uhyo/bfdev">GitHub</a> · <a href="https://github.com/uhyo/bfdev/blob/master/README.md">Reference</a> · <a href="https://github.com/uhyo/bfdev/tree/master/examples">Examples</a></span>
</div></footer>

<script>
{{
  for (const b of document.querySelectorAll('[data-copy]')) {{
    b.addEventListener('click', async () => {{
      const t = document.getElementById(b.dataset.copy).textContent;
      try {{ await navigator.clipboard.writeText(t); b.textContent = 'Copied'; }}
      catch (e) {{ b.textContent = 'Select and copy'; }}
      setTimeout(() => {{ b.textContent = 'Copy'; }}, 1600);
    }});
  }}
}}
</script>
</body>
</html>
"""


open(OUT, "w").write(page())
