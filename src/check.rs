//! Static analysis: lints and static pointer tracking.
//!
//! The pointer is tracked as a known cell index, as an offset from a symbol
//! (a `{mark F}` or the entry of a loop whose position is unknown), or as unknown.
//! A loop is balanced when its body brings the pointer back to where it entered;
//! then the position after the loop is the position before it.

use crate::source::{BinOp, CmpOp, Cmd, Diag, Expr, Lhs, OpKind, Program, Severity, NONE};
use std::collections::HashSet;
use serde::Serialize;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sp {
    Known(i64),
    Sym(u32, i64),
    Unknown,
}

impl Sp {
    fn add(self, d: i64) -> Sp {
        match self {
            Sp::Known(x) => Sp::Known(x + d),
            Sp::Sym(s, o) => Sp::Sym(s, o + d),
            Sp::Unknown => Sp::Unknown,
        }
    }
    /// self - other, when both are counted from the same place.
    fn diff(self, other: Sp) -> Option<i64> {
        match (self, other) {
            (Sp::Known(a), Sp::Known(b)) => Some(a - b),
            (Sp::Sym(r, a), Sp::Sym(q, b)) if r == q => Some(a - b),
            _ => None,
        }
    }
}

#[derive(Serialize, Clone)]
pub struct LinePtr {
    pub line: u32,
    /// Pointer before the first command on the line: a number, "F+3" (relative to a
    /// mark), "L12+3" (relative to where the loop on line 12 started), or null.
    pub start: Option<String>,
    pub end: Option<String>,
}

#[derive(Serialize, Clone)]
pub struct LoopInfo {
    pub line: u32,
    pub col: u32,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub label: String,
    /// Pointer when the loop is entered.
    pub entry: Option<String>,
    /// Net pointer movement of one iteration, if known.
    pub net: Option<i64>,
    pub balanced: bool,
}

#[derive(Serialize)]
pub struct Stats {
    pub commands: usize,
    pub loops: usize,
    pub max_depth: usize,
    pub lines: usize,
    pub assertions: usize,
    pub markers: usize,
}

pub struct Analysis {
    pub diags: Vec<Diag>,
    pub lines: Vec<LinePtr>,
    pub loops: Vec<LoopInfo>,
    pub stats: Stats,
}

struct Walker<'a> {
    p: &'a Program,
    /// `{layout}` names: in `p=NAME+k`, these are cells, not marks.
    layout: HashSet<String>,
    syms: Vec<String>,
    marks: HashMap<String, Sp>,
    /// Display string of the pointer before / after each op (recorded walk only).
    before: Vec<Option<String>>,
    after: Vec<Option<String>>,
    diags: Vec<Diag>,
    loops: Vec<LoopInfo>,
    /// Pointer state just before each `[` (for the if-zero idiom).
    open_state: HashMap<usize, Sp>,
}

/// `p`, `p+k`, `k+p`, `p-k` -> k
fn ptr_plus_const(e: &Expr) -> Option<i64> {
    match e {
        Expr::Ptr => Some(0),
        Expr::Bin(BinOp::Add, a, b) => match (a.as_ref(), b.constant(), a.constant(), b.as_ref()) {
            (Expr::Ptr, Some(k), _, _) | (_, _, Some(k), Expr::Ptr) => Some(k),
            _ => None,
        },
        Expr::Bin(BinOp::Sub, a, b) => match (a.as_ref(), b.constant()) {
            (Expr::Ptr, Some(k)) => Some(-k),
            _ => None,
        },
        _ => None,
    }
}

/// The if-zero idiom `>+<[>-]>[- ... >]<<` (or its mirror): the loop at `open` runs at
/// most once, so ending one cell away from its start is intended. Recognised by the
/// loop just before it, `[>-]>` (`[<-]<`), and a body that starts by clearing its flag.
fn runs_once(p: &crate::source::Program, open: usize, net: i64) -> bool {
    if_idiom(p, open) == Some(net)
}

/// If the loop at `open` is the second loop of the if-zero idiom, the direction of
/// its one-cell move: +1 for `>+<[>-]>[-...>]`, -1 for the mirror.
fn if_idiom(p: &crate::source::Program, open: usize) -> Option<i64> {
    let (step, net) = match p.ops.get(open.wrapping_sub(1)).map(|o| o.kind) {
        Some(OpKind::Cmd(Cmd::Right)) => (Cmd::Right, 1),
        Some(OpKind::Cmd(Cmd::Left)) => (Cmd::Left, -1),
        _ => return None,
    };
    let cmd = |j: usize| match p.ops.get(j).map(|o| o.kind) {
        Some(OpKind::Cmd(c)) => Some(c),
        _ => None,
    };
    let first_in_body = (open + 1..p.jump[open] as usize).find(|&j| matches!(p.ops[j].kind, OpKind::Cmd(_)));
    let ok = open >= 5
        && cmd(open - 1) == Some(step)
        && cmd(open - 2) == Some(Cmd::Close)
        && cmd(open - 3) == Some(Cmd::Dec)
        && cmd(open - 4) == Some(step)
        && cmd(open - 5) == Some(Cmd::Open)
        && first_in_body.and_then(cmd) == Some(Cmd::Dec)
        && p.jump[open - 5] as usize == open - 2;
    ok.then_some(net)
}

impl Walker<'_> {
    fn fresh(&mut self, name: String) -> Sp {
        self.syms.push(name);
        Sp::Sym(self.syms.len() as u32 - 1, 0)
    }

    fn show(&self, s: Sp) -> Option<String> {
        let rel = |name: &str, o: i64| match o {
            0 => name.to_string(),
            o if o > 0 => format!("{name}+{o}"),
            o => format!("{name}{o}"),
        };
        match s {
            Sp::Known(x) => Some(x.to_string()),
            Sp::Unknown => None,
            Sp::Sym(r, o) => {
                // Prefer a mark name that is counted from the same symbol.
                let mut best: Option<(&String, i64)> = None;
                for (n, m) in &self.marks {
                    if let Sp::Sym(q, mo) = m {
                        if *q == r && best.is_none_or(|(b, bo)| ((o - mo).abs(), n) < ((o - bo).abs(), b)) {
                            best = Some((n, *mo));
                        }
                    }
                }
                Some(match best {
                    Some((n, mo)) => rel(n, o - mo),
                    None => rel(&self.syms[r as usize], o),
                })
            }
        }
    }

    /// `record`: store display positions. `diag`: report mismatches (the start state is
    /// a true one, e.g. the first iteration of a loop entered from a known position).
    fn walk(&mut self, from: usize, to: usize, mut s: Sp, record: bool, diag: bool) -> Sp {
        let mut i = from;
        while i < to {
            if record {
                self.before[i] = self.show(s);
            }
            match self.p.ops[i].kind {
                OpKind::Cmd(Cmd::Left) => s = s.add(-1),
                OpKind::Cmd(Cmd::Right) => s = s.add(1),
                OpKind::Cmd(Cmd::Open) => {
                    let close = self.p.jump[i] as usize;
                    let line = self.p.ops[i].pos.line;
                    let col = self.p.ops[i].pos.col;
                    let same_line = self.p.ops.iter().filter(|o| o.pos.line == line && o.kind == OpKind::Cmd(Cmd::Open)).count() > 1;
                    let lname = if same_line { format!("L{line}:{col}") } else { format!("L{line}") };
                    self.open_state.insert(i, s);
                    // The if-zero idiom: the body runs only when the first loop was
                    // skipped, so it starts one cell past where that loop started.
                    let idiom = if_idiom(self.p, i)
                        .and_then(|d| self.open_state.get(&(i - 5)).copied().filter(|b| *b != Sp::Unknown).map(|b| (d, b)));
                    let s_in = match idiom {
                        Some((d, b)) => b.add(d),
                        None => s,
                    };
                    let entry = if s_in == Sp::Unknown { self.fresh(lname.clone()) } else { s_in };
                    let saved = self.marks.clone();
                    let end = self.walk(i + 1, close, entry, false, diag);
                    let end_marks = std::mem::take(&mut self.marks);
                    let balanced = end == entry;
                    if record {
                        self.marks = saved.clone();
                        let start = if balanced { entry } else { self.fresh(lname) };
                        let entry_str = self.show(entry);
                        self.after[i] = self.show(start);
                        let idx = self.loops.len();
                        self.loops.push(LoopInfo {
                            line,
                            col,
                            label: self.p.loop_label(i),
                            entry: entry_str,
                            net: end.diff(entry),
                            balanced,
                        });
                        let e = self.walk(i + 1, close, start, true, true);
                        if !balanced {
                            self.loops[idx].net = e.diff(start);
                        }
                        self.before[close] = self.show(e);
                        if let Some(net) = self.loops[idx].net.filter(|n| *n != 0) {
                            let body = &self.p.ops[i + 1..close];
                            let changes = body.iter().any(|o| matches!(o.kind, OpKind::Cmd(Cmd::Inc | Cmd::Dec | Cmd::In)));
                            let annotated = body.iter().any(|o| matches!(o.kind, OpKind::Assert(_)));
                            // Moves in both directions at the body's own level: the body
                            // looks like it means to come back (a copy or a transfer).
                            let (mut right, mut left) = (false, false);
                            let mut j = i + 1;
                            while j < close {
                                match self.p.ops[j].kind {
                                    OpKind::Cmd(Cmd::Right) => right = true,
                                    OpKind::Cmd(Cmd::Left) => left = true,
                                    OpKind::Cmd(Cmd::Open) => j = self.p.jump[j] as usize,
                                    _ => {}
                                }
                                j += 1;
                            }
                            if changes && !annotated && right && left && !runs_once(self.p, i, net) {
                                self.diags.push(Diag::new(
                                    Severity::Warning,
                                    "moving-loop",
                                    self.p.ops[i].pos,
                                    format!(
                                        "this loop moves right and left but ends {net:+} from where it started each time; if it is a walk, say so with `{{mark W}}` after the `[` and `{{p=W{net:+}}}` before the `]`; if the body runs at most once, end it with `{{c=0}}`; otherwise a `<` or `>` is miscounted"
                                    ),
                                ));
                            }
                        }
                    }
                    // The body may run any number of times (or none), so after the loop
                    // only marks that the body leaves unchanged are still known.
                    self.marks = saved.into_iter().filter(|(k, v)| end_marks.get(k) == Some(v)).collect();
                    s = match idiom {
                        // Both paths end two cells past the first loop's start.
                        Some((d, b)) if end == entry.add(d) => b.add(2 * d),
                        _ if balanced => entry,
                        _ => Sp::Unknown,
                    };
                    if record {
                        self.after[close] = self.show(s);
                    }
                    i = close + 1;
                    continue;
                }
                OpKind::Assert(a) => {
                    let ann = &self.p.annots[a as usize];
                    for c in &ann.conds {
                        let Lhs::Expr(lhs) = &c.lhs else { continue };
                        if c.op != CmpOp::Eq {
                            continue;
                        }
                        if *lhs == Expr::Ptr {
                            // p = N, or p = F + k where F is a mark (not a layout cell)
                            let expected = if let Some(v) = c.rhs.constant() {
                                Sp::Known(v)
                            } else if let Some((n, k)) = c.rhs.name_plus_const().filter(|(n, _)| !self.layout.contains(*n)) {
                                self.marks.get(n).map(|m| m.add(k)).unwrap_or(Sp::Unknown)
                            } else {
                                Sp::Unknown
                            };
                            if expected == Sp::Unknown {
                                if let (true, Sp::Unknown, Some((n, _))) = (diag && record, s, c.rhs.name_plus_const()) {
                                    if !self.layout.contains(n) {
                                        self.diags.push(Diag::new(
                                            Severity::Info,
                                            "unanchored",
                                            self.p.ops[i].pos,
                                            format!(
                                                "`{}` does not set the static position here: mark {n} is not known at this point (it is set inside a loop, or only on some paths)",
                                                c.text
                                            ),
                                        ));
                                    }
                                }
                                continue;
                            }
                            if diag {
                                if let Some(d) = s.diff(expected) {
                                    if d != 0 {
                                        let msg = format!(
                                            "annotation says {}, but the pointer is statically at {} here ({:+} off)",
                                            c.text,
                                            self.show(s).unwrap_or_default(),
                                            d
                                        );
                                        self.diags.push(Diag::new(Severity::Error, "pointer-mismatch", self.p.ops[i].pos, msg));
                                    }
                                }
                            }
                            s = expected;
                        } else if let (Expr::Bin(BinOp::Mod, a, m), Some(r)) = (lhs, c.rhs.constant()) {
                            // p % M = R
                            if let (Expr::Ptr, Some(m), true, Sp::Known(x)) = (a.as_ref(), m.constant(), diag, s) {
                                if m > 0 && x.rem_euclid(m) != r {
                                    let msg = format!("annotation says {}, but the pointer is statically at {x} here", c.text);
                                    self.diags.push(Diag::new(Severity::Error, "pointer-mismatch", self.p.ops[i].pos, msg));
                                }
                            }
                        }
                    }
                    for (n, e) in &ann.marks {
                        let v = match e {
                            None => s,
                            Some(e) => {
                                if let Some(k) = ptr_plus_const(e) {
                                    s.add(k)
                                } else if let Some(v) = e.constant() {
                                    Sp::Known(v)
                                } else if let Some((m, k)) = e.name_plus_const().filter(|(m, _)| !self.layout.contains(*m)) {
                                    self.marks.get(m).map(|x| x.add(k)).unwrap_or(Sp::Unknown)
                                } else {
                                    Sp::Unknown
                                }
                            }
                        };
                        let v = if v == Sp::Unknown { self.fresh(n.clone()) } else { v };
                        if e.is_none() {
                            s = v;
                        } else if s == Sp::Unknown {
                            // `{mark E=p+3}` where p is unknown: count p from E from now on.
                            if let Some(k) = e.as_ref().and_then(ptr_plus_const) {
                                s = v.add(-k);
                            }
                        }
                        self.marks.insert(n.clone(), v);
                    }
                }
                _ => {}
            }
            if record {
                self.after[i] = self.show(s);
            }
            i += 1;
        }
        s
    }
}

pub fn analyze(p: &Program, start_ptr: i64, allow: &[String]) -> Analysis {
    let mut diags = p.diags.clone();
    let ops = &p.ops;
    let n = ops.len();
    let mut stats = Stats {
        commands: ops.iter().filter(|o| matches!(o.kind, OpKind::Cmd(_))).count(),
        loops: ops.iter().filter(|o| matches!(o.kind, OpKind::Cmd(Cmd::Open))).count(),
        max_depth: 0,
        lines: p.lines.len(),
        assertions: p.annots.len(),
        markers: ops.iter().filter(|o| matches!(o.kind, OpKind::Marker)).count(),
    };
    if p.has_errors() {
        diags.retain(|d| !allow.iter().any(|a| a == d.code));
        return Analysis { diags, lines: Vec::new(), loops: Vec::new(), stats };
    }

    // ---- lints ----
    let prev_cmd = |i: usize| -> Option<usize> { (0..i).rev().find(|&j| matches!(ops[j].kind, OpKind::Cmd(_))) };
    let mut seen_effect = false;
    for i in 0..n {
        // A {requires} describes cells set before this code runs.
        if let OpKind::Assert(a) = ops[i].kind {
            if p.annots[a as usize].kind == crate::source::AnnKind::Requires {
                seen_effect = true;
            }
        }
        let OpKind::Cmd(c) = ops[i].kind else { continue };
        match c {
            Cmd::Open => {
                if p.jump[i] as usize == i + 1 {
                    diags.push(Diag::new(Severity::Warning, "empty-loop", ops[i].pos, "`[]` loops forever if the cell is non-zero"));
                }
                if let Some(j) = prev_cmd(i) {
                    if ops[j].kind == OpKind::Cmd(Cmd::Close) {
                        diags.push(
                            Diag::new(
                                Severity::Warning,
                                "dead-loop",
                                ops[i].pos,
                                "this loop never runs: the cell is always 0 right after the loop that ends just before it",
                            )
                            .related(ops[j].pos),
                        );
                    }
                }
                if !seen_effect && p.parent[i] == NONE {
                    diags.push(Diag::new(
                        Severity::Info,
                        "leading-loop",
                        ops[i].pos,
                        "this loop runs before any cell is changed, so it never executes (a comment loop?)",
                    ));
                }
            }
            Cmd::Inc | Cmd::Dec | Cmd::In => seen_effect = true,
            _ => {}
        }
        if i > 0 && ops[i - 1].pos.line == ops[i].pos.line {
            if let OpKind::Cmd(pc) = ops[i - 1].kind {
                let cancel = matches!((pc, c), (Cmd::Inc, Cmd::Dec) | (Cmd::Dec, Cmd::Inc) | (Cmd::Left, Cmd::Right) | (Cmd::Right, Cmd::Left));
                if cancel {
                    diags.push(Diag::new(Severity::Info, "cancelling-ops", ops[i - 1].pos, format!("`{}{}` cancels out", pc.ch(), c.ch())));
                }
            }
        }
    }

    let mut depth = 0usize;
    for op in ops {
        match op.kind {
            OpKind::Cmd(Cmd::Open) => {
                depth += 1;
                stats.max_depth = stats.max_depth.max(depth);
            }
            OpKind::Cmd(Cmd::Close) => depth -= 1,
            _ => {}
        }
    }

    // ---- names and config ----
    let mut known: HashSet<String> = p.layout.iter().map(|(n, _)| n.clone()).collect();
    for a in &p.annots {
        for (n, _) in &a.marks {
            known.insert(n.clone());
        }
    }
    for (n, addr) in &p.layout {
        if let crate::source::Base::Name(m) = &addr.base {
            if !known.contains(m) {
                diags.push(Diag::new(Severity::Error, "unknown-name", ops.first().map(|o| o.pos).unwrap_or(crate::source::Pos { line: 1, col: 1 }), format!("layout name `{n}` is relative to `{m}`, but no {{mark {m}}} exists")));
            }
        }
    }
    for (op, a) in ops.iter().filter_map(|o| if let OpKind::Assert(a) = o.kind { Some((o, &p.annots[a as usize])) } else { None }) {
        let mut used = Vec::new();
        for c in &a.conds {
            if let Lhs::Expr(e) = &c.lhs {
                e.names(&mut used);
            } else if let Lhs::Range(x, y) = &c.lhs {
                for ad in [x, y] {
                    if let crate::source::Base::Name(n) = &ad.base {
                        used.push(n.clone());
                    }
                }
            }
            c.rhs.names(&mut used);
        }
        for (_, e) in &a.marks {
            if let Some(e) = e {
                e.names(&mut used);
            }
        }
        for n in used {
            if !known.contains(&n) {
                diags.push(Diag::new(
                    Severity::Error,
                    "unknown-name",
                    op.pos,
                    format!("`{n}` is neither a {{layout}} name nor set by any {{mark}}"),
                ));
            }
        }
    }
    {
        let mut cfg = crate::machine::Config::default();
        for (k, v, pos) in &p.pragmas {
            if let Err(e) = cfg.set(k, v) {
                diags.push(Diag::new(Severity::Error, "bad-config", *pos, e));
            }
        }
    }

    // ---- static pointer positions ----
    let mut w = Walker {
        p,
        layout: p.layout.iter().map(|(n, _)| n.clone()).collect(),
        open_state: HashMap::new(),
        syms: Vec::new(),
        marks: HashMap::new(),
        before: vec![None; n],
        after: vec![None; n],
        diags: Vec::new(),
        loops: Vec::new(),
    };
    w.walk(0, n, Sp::Known(start_ptr), true, true);
    // One pointer mismatch can be seen from several loop contexts; keep the
    // last report (it is the innermost, relative one).
    let mut seen = HashSet::new();
    let mut own: Vec<Diag> = Vec::new();
    for d in w.diags.into_iter().rev() {
        if d.code != "pointer-mismatch" || seen.insert((d.line, d.col)) {
            own.push(d);
        }
    }
    own.reverse();
    diags.extend(own);

    let mut first: Vec<Option<usize>> = vec![None; p.lines.len()];
    let mut last: Vec<Option<usize>> = vec![None; p.lines.len()];
    for (i, op) in ops.iter().enumerate() {
        let l = (op.pos.line - 1) as usize;
        if first[l].is_none() {
            first[l] = Some(i);
        }
        last[l] = Some(i);
    }
    let mut lines = Vec::new();
    for l in 0..p.lines.len() {
        if let (Some(f), Some(e)) = (first[l], last[l]) {
            lines.push(LinePtr { line: l as u32 + 1, start: w.before[f].clone(), end: w.after[e].clone() });
        }
    }
    let mut loops = w.loops;
    loops.sort_by_key(|l| (l.line, l.col));
    diags.retain(|d| !allow.iter().any(|a| a == d.code));
    diags.sort_by_key(|d| (d.line, d.col));
    diags.dedup_by(|a, b| (a.line, a.col, a.code, &a.message) == (b.line, b.col, b.code, &b.message));
    Analysis { diags, lines, loops, stats }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(src: &str) -> Vec<(u32, Option<String>, Option<String>)> {
        let p = Program::parse("t", src);
        analyze(&p, 0, &[]).lines.into_iter().map(|l| (l.line, l.start, l.end)).collect()
    }

    fn s(x: &str) -> Option<String> {
        Some(x.to_string())
    }

    #[test]
    fn tracks_pointer_through_balanced_loops() {
        assert_eq!(
            lines(">>\n[->+<]\n>\n[>]\n{p=10}<\n"),
            vec![(1, s("0"), s("2")), (2, s("2"), s("2")), (3, s("2"), s("3")), (4, s("3"), None), (5, None, s("9"))]
        );
    }

    #[test]
    fn loops_with_unbalanced_inner_loops_stay_known_when_anchored() {
        // the outer loop ends with an anchor back at its entry, so it is balanced
        let l = lines(">[-]<\n[>[>]{p=5}<<<<<]\n>");
        assert_eq!(l[1], (2, s("0"), s("0")));
        assert_eq!(l[2], (3, s("0"), s("1")));
    }

    #[test]
    fn unknown_entry_becomes_relative() {
        // after a scan loop, a balanced loop is tracked relative to where it started
        let l = lines("[>]\n[\n->>+<<\n]");
        assert_eq!(l[2], (3, s("L2"), s("L2")));
    }

    #[test]
    fn marks_give_relative_positions_and_checks() {
        let p = Program::parse("t", "[>]{mark F}\n>>{p=F+2}\n>{p=F+2}");
        let a = analyze(&p, 0, &[]);
        assert_eq!(a.lines[1].end, s("F+2"));
        let bad: Vec<_> = a.diags.iter().filter(|d| d.code == "pointer-mismatch").map(|d| d.line).collect();
        assert_eq!(bad, vec![3]);
    }

    #[test]
    fn moving_frame_loop_reports_net_movement() {
        let p = Program::parse("t", "+[{mark F}>>+<{p=F+1}]");
        let a = analyze(&p, 0, &[]);
        assert_eq!(a.loops[0].net, Some(1));
        assert!(!a.loops[0].balanced);
        assert!(a.diags.iter().all(|d| d.code != "pointer-mismatch"), "{:?}", a.diags);
    }

    #[test]
    fn absolute_anchor_inside_unbalanced_loop_is_checked_on_first_iteration() {
        let p = Program::parse("t", "+[>+<{p=1}-]");
        let a = analyze(&p, 0, &[]);
        assert_eq!(a.diags.iter().filter(|d| d.code == "pointer-mismatch").count(), 1, "{:?}", a.diags);
    }

    #[test]
    fn modulo_assertion_is_checked() {
        let p = Program::parse("t", ">>>{p%3=1}");
        let a = analyze(&p, 0, &[]);
        assert!(a.diags.iter().any(|d| d.code == "pointer-mismatch"));
    }

    #[test]
    fn flags_mismatched_pointer_assertion() {
        let p = Program::parse("t", ">>{p=1}");
        let a = analyze(&p, 0, &[]);
        assert!(a.diags.iter().any(|d| d.code == "pointer-mismatch"));
    }

    #[test]
    fn lints() {
        let p = Program::parse("t", "[comment]+[-][.]+-[]\n<\n>");
        let a = analyze(&p, 0, &[]);
        let codes: Vec<_> = a.diags.iter().map(|d| d.code).collect();
        assert!(codes.contains(&"leading-loop"));
        assert!(codes.contains(&"dead-loop"));
        assert!(codes.contains(&"empty-loop"));
        assert_eq!(codes.iter().filter(|c| **c == "cancelling-ops").count(), 1, "only on the same line");
        let a = analyze(&p, 0, &["cancelling-ops".to_string()]);
        assert!(a.diags.iter().all(|d| d.code != "cancelling-ops"));
    }
}
