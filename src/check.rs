//! Static analysis: lints and static pointer tracking.

use crate::source::{CmpOp, Cmd, Diag, Lhs, OpKind, Program, Severity, NONE};
use serde::Serialize;

#[derive(Serialize, Clone)]
pub struct LinePtr {
    pub line: u32,
    /// Pointer position before the first command on the line, if statically known.
    pub start: Option<i64>,
    /// Pointer position after the last command on the line, if statically known.
    pub end: Option<i64>,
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
    pub stats: Stats,
}

fn anchor(p: &Program, a: u32) -> Option<i64> {
    p.annots[a as usize]
        .conds
        .iter()
        .find(|c| c.lhs == Lhs::Ptr && c.op == CmpOp::Eq)
        .map(|c| c.value)
}

/// Pass 1: is each loop balanced (pointer returns to where it entered)?
fn balance(p: &Program) -> Vec<bool> {
    // net movement of a loop body, None if unknown
    fn net(p: &Program, open: usize, bal: &mut Vec<bool>) -> Option<i64> {
        let close = p.jump[open] as usize;
        let mut d = Some(0i64);
        let mut j = open + 1;
        while j < close {
            match p.ops[j].kind {
                OpKind::Cmd(Cmd::Left) => d = d.map(|x| x - 1),
                OpKind::Cmd(Cmd::Right) => d = d.map(|x| x + 1),
                OpKind::Cmd(Cmd::Open) => {
                    let inner = net(p, j, bal);
                    if inner != Some(0) {
                        d = None;
                    }
                    j = p.jump[j] as usize;
                }
                OpKind::Assert(a) if anchor(p, a).is_some() => d = None,
                _ => {}
            }
            j += 1;
        }
        bal[open] = d == Some(0);
        d
    }
    let mut bal = vec![false; p.ops.len()];
    let mut j = 0;
    while j < p.ops.len() {
        if let OpKind::Cmd(Cmd::Open) = p.ops[j].kind {
            net(p, j, &mut bal);
            j = p.jump[j] as usize;
        }
        j += 1;
    }
    bal
}

pub fn analyze(p: &Program, start_ptr: i64) -> Analysis {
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
    let mut lines: Vec<LinePtr> = Vec::new();
    if p.has_errors() {
        return Analysis { diags, lines, stats };
    }

    // ---- lints ----
    let prev_cmd = |i: usize| -> Option<usize> { (0..i).rev().find(|&j| matches!(ops[j].kind, OpKind::Cmd(_))) };
    let mut seen_effect = false; // has any +,-,, run before (in program order)?
    for i in 0..n {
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
        if let Some(j) = prev_cmd(i) {
            if let OpKind::Cmd(pc) = ops[j].kind {
                let cancel = matches!((pc, c), (Cmd::Inc, Cmd::Dec) | (Cmd::Dec, Cmd::Inc) | (Cmd::Left, Cmd::Right) | (Cmd::Right, Cmd::Left));
                if cancel && j + 1 == i {
                    diags.push(Diag::new(Severity::Info, "cancelling-ops", ops[j].pos, format!("`{}{}` cancels out", pc.ch(), c.ch())));
                }
            }
        }
    }

    // ---- depth ----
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

    // ---- pass 2: static pointer positions ----
    let bal = balance(p);
    let mut cur = Some(start_ptr);
    let mut stack: Vec<Option<i64>> = Vec::new();
    let mut before = vec![None; n];
    let mut after = vec![None; n];
    for i in 0..n {
        before[i] = cur;
        match ops[i].kind {
            OpKind::Cmd(Cmd::Left) => cur = cur.map(|x| x - 1),
            OpKind::Cmd(Cmd::Right) => cur = cur.map(|x| x + 1),
            OpKind::Cmd(Cmd::Open) => {
                stack.push(cur);
                if !bal[i] {
                    cur = None;
                }
            }
            OpKind::Cmd(Cmd::Close) => {
                let entry = stack.pop().flatten();
                let o = p.jump[i] as usize;
                cur = if bal[o] { entry } else { None };
            }
            OpKind::Assert(a) => {
                if let Some(v) = anchor(p, a) {
                    if let Some(x) = cur {
                        if x != v {
                            diags.push(Diag::new(
                                Severity::Error,
                                "pointer-mismatch",
                                ops[i].pos,
                                format!("annotation says p={v}, but the pointer is statically at {x} here"),
                            ));
                        }
                    }
                    cur = Some(v);
                }
            }
            _ => {}
        }
        after[i] = cur;
    }
    let mut first: Vec<Option<usize>> = vec![None; p.lines.len()];
    let mut last: Vec<Option<usize>> = vec![None; p.lines.len()];
    for (i, op) in ops.iter().enumerate() {
        let l = (op.pos.line - 1) as usize;
        if first[l].is_none() {
            first[l] = Some(i);
        }
        last[l] = Some(i);
    }
    for l in 0..p.lines.len() {
        if let (Some(f), Some(e)) = (first[l], last[l]) {
            lines.push(LinePtr { line: l as u32 + 1, start: before[f], end: after[e] });
        }
    }
    diags.sort_by_key(|d| (d.line, d.col));
    Analysis { diags, lines, stats }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tracks_pointer_through_balanced_loops() {
        let p = Program::parse("t", ">>\n[->+<]\n>\n[>]\n{p=10}<\n");
        let a = analyze(&p, 0);
        let s: Vec<_> = a.lines.iter().map(|l| (l.line, l.start, l.end)).collect();
        assert_eq!(s, vec![(1, Some(0), Some(2)), (2, Some(2), Some(2)), (3, Some(2), Some(3)), (4, Some(3), None), (5, None, Some(9))]);
    }

    #[test]
    fn flags_mismatched_pointer_assertion() {
        let p = Program::parse("t", ">>{p=1}");
        let a = analyze(&p, 0);
        assert!(a.diags.iter().any(|d| d.code == "pointer-mismatch"));
    }

    #[test]
    fn lints() {
        let p = Program::parse("t", "[comment]+[-][.]+-[]");
        let a = analyze(&p, 0);
        let codes: Vec<_> = a.diags.iter().map(|d| d.code).collect();
        assert!(codes.contains(&"leading-loop"));
        assert!(codes.contains(&"dead-loop"));
        assert!(codes.contains(&"empty-loop"));
        assert!(codes.contains(&"cancelling-ops"));
    }
}
