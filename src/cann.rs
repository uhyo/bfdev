//! Annotations compiled for the fast interpreter: names are resolved to mark slots
//! and cell addresses once, so that an assertion in a hot loop costs a few loads
//! instead of string hashing. Anything unusual falls back to the plain evaluator,
//! and any failure is re-checked by `Machine::apply_annotation`, which builds the
//! exact error message.

use crate::machine::Machine;
use crate::source::{AnnKind, Addr, Annotation, Base, BinOp, CmpOp, Expr, Lhs, Program};
use std::collections::HashSet;

#[derive(Clone, Debug)]
pub enum CAddr {
    Abs(i64),
    Ptr(i64),
    Mark(u32, i64),
    Slow(Addr),
}

#[derive(Clone, Debug)]
pub enum CExpr {
    Int(i64),
    Ptr,
    Cell,
    Steps,
    Out,
    Read,
    Last,
    At(CAddr),
    MarkPos(u32),
    Neg(Box<CExpr>),
    Bin(BinOp, Box<CExpr>, Box<CExpr>),
    Cmp(CmpOp, Box<CExpr>, Box<CExpr>),
    Ite(Box<CExpr>, Box<CExpr>, Box<CExpr>),
    /// `old(e)` of the innermost running contract, by index.
    Old(u32),
    Slow(Expr),
}

#[derive(Clone, Debug)]
pub enum CLhs {
    Expr(CExpr),
    Range(CAddr, CAddr),
    Span(CExpr, CExpr),
}

#[derive(Clone, Debug)]
pub struct CCond {
    pub lhs: CLhs,
    pub op: CmpOp,
    pub rhs: CExpr,
}

#[derive(Clone, Debug)]
pub struct CAnn {
    /// Take the plain evaluator (contracts whose ranges have expression ends).
    pub slow: bool,
    pub kind: AnnKind,
    pub conds: Vec<CCond>,
    pub marks: Vec<(u32, Option<CExpr>)>,
    /// Requires: the `old(...)` values to save.
    pub olds: Vec<CExpr>,
    /// Requires: `modifies` (None: not given, nothing is checked) and the named cells.
    pub mods: Option<Vec<(CAddr, CAddr)>>,
    pub keeps: Vec<(CAddr, CAddr)>,
}

struct Ctx<'a> {
    m: &'a mut Machine,
    /// Names that some `{mark}` in the program (or a preset) may set.
    marked: HashSet<String>,
}

impl Ctx<'_> {
    fn addr(&mut self, a: &Addr, depth: u32) -> CAddr {
        match &a.base {
            Base::Abs => CAddr::Abs(a.off),
            Base::Ptr => CAddr::Ptr(a.off),
            Base::Name(n) => {
                let layout = self.m.names.get(n).cloned();
                match layout {
                    // `resolve` prefers a mark; a name that is only a mark is a slot.
                    None => CAddr::Mark(self.m.marks.slot(n), a.off),
                    Some(t) if !self.marked.contains(n) && depth < 8 => match self.addr(&t, depth + 1) {
                        CAddr::Abs(o) => CAddr::Abs(o + a.off),
                        CAddr::Ptr(o) => CAddr::Ptr(o + a.off),
                        CAddr::Mark(s, o) => CAddr::Mark(s, o + a.off),
                        CAddr::Slow(_) => CAddr::Slow(a.clone()),
                    },
                    _ => CAddr::Slow(a.clone()),
                }
            }
        }
    }

    fn expr(&mut self, e: &Expr) -> CExpr {
        match e {
            Expr::Int(v) => CExpr::Int(*v),
            Expr::Ptr => CExpr::Ptr,
            Expr::Cell => CExpr::Cell,
            Expr::Steps => CExpr::Steps,
            Expr::Out => CExpr::Out,
            Expr::Read => CExpr::Read,
            Expr::Last => CExpr::Last,
            Expr::At(a) => CExpr::At(self.addr(a, 0)),
            Expr::Name(n) => {
                // `value` prefers a layout name; a name that is not one is a mark position.
                if let Some(t) = self.m.names.get(n).cloned() {
                    match self.addr(&t, 1) {
                        CAddr::Slow(_) => CExpr::Slow(e.clone()),
                        a => CExpr::At(a),
                    }
                } else {
                    CExpr::MarkPos(self.m.marks.slot(n))
                }
            }
            Expr::Neg(x) => CExpr::Neg(Box::new(self.expr(x))),
            Expr::Bin(op, a, b) => CExpr::Bin(*op, Box::new(self.expr(a)), Box::new(self.expr(b))),
            Expr::Cmp(op, a, b) => CExpr::Cmp(*op, Box::new(self.expr(a)), Box::new(self.expr(b))),
            Expr::Ite(c, a, b) => CExpr::Ite(Box::new(self.expr(c)), Box::new(self.expr(a)), Box::new(self.expr(b))),
            Expr::OldRef(k) => CExpr::Old(*k),
            Expr::Old(_) | Expr::Pos(_) | Expr::Next0(_) | Expr::Prev0(_) | Expr::AtPos(_) => CExpr::Slow(e.clone()),
        }
    }
}

/// Compile every annotation of `p` against the machine's layout names.
pub fn compile_all(p: &Program, m: &mut Machine) -> Vec<CAnn> {
    let mut marked: HashSet<String> = p.annots.iter().flat_map(|a| a.marks.iter().map(|(n, _)| n.clone())).collect();
    marked.extend(m.marks.iter().map(|(n, _)| n.clone()));
    let mut cx = Ctx { m, marked };
    p.annots
        .iter()
        .map(|a: &Annotation| CAnn {
            slow: !a.modifies_spans.is_empty() || !a.keep_spans.is_empty(),
            kind: a.kind,
            olds: a.olds.iter().map(|e| cx.expr(e)).collect(),
            mods: a.modifies.as_ref().map(|v| v.iter().map(|(x, y)| (cx.addr(x, 0), cx.addr(y, 0))).collect()),
            keeps: a.keep.iter().map(|(x, y)| (cx.addr(x, 0), cx.addr(y, 0))).collect(),
            conds: a
                .conds
                .iter()
                .map(|c| CCond {
                    lhs: match &c.lhs {
                        Lhs::Expr(e) => CLhs::Expr(cx.expr(e)),
                        Lhs::Range(x, y) => CLhs::Range(cx.addr(x, 0), cx.addr(y, 0)),
                        Lhs::Span(x, y) => CLhs::Span(cx.expr(x), cx.expr(y)),
                    },
                    op: c.op,
                    rhs: cx.expr(&c.rhs),
                })
                .collect(),
            marks: a.marks.iter().map(|(n, e)| (cx.m.marks.slot(n), e.as_ref().map(|e| cx.expr(e)))).collect(),
        })
        .collect()
}

#[inline]
fn addr(m: &Machine, a: &CAddr) -> Option<i64> {
    match a {
        CAddr::Abs(o) => Some(*o),
        CAddr::Ptr(o) => Some(m.ptr() + o),
        CAddr::Mark(s, o) => m.marks.get_slot(*s).map(|v| v + o),
        CAddr::Slow(a) => m.resolve(a).ok(),
    }
}

fn value(m: &Machine, e: &CExpr) -> Option<i64> {
    Some(match e {
        CExpr::Int(v) => *v,
        CExpr::Ptr => m.ptr(),
        CExpr::Cell => m.cell() as i64,
        CExpr::Steps => m.steps as i64,
        CExpr::Out => m.out.len() as i64,
        CExpr::Read => m.inpos as i64,
        CExpr::Last => m.last_in,
        CExpr::At(a) => m.at(addr(m, a)?) as i64,
        CExpr::MarkPos(s) => m.marks.get_slot(*s)?,
        CExpr::Neg(x) => value(m, x)?.checked_neg()?,
        CExpr::Bin(op, a, b) => op.apply(value(m, a)?, value(m, b)?).ok()?,
        CExpr::Cmp(op, a, b) => op.apply(value(m, a)?, value(m, b)?) as i64,
        CExpr::Old(k) => *m.frames.last()?.olds.get(*k as usize)?,
        CExpr::Ite(c, a, b) => {
            if value(m, c)? != 0 {
                value(m, a)?
            } else {
                value(m, b)?
            }
        }
        CExpr::Slow(e) => m.value(e).ok()?,
    })
}

fn holds(m: &Machine, c: &CCond) -> Option<bool> {
    let want = value(m, &c.rhs)?;
    match &c.lhs {
        CLhs::Expr(e) => Some(c.op.apply(value(m, e)?, want)),
        CLhs::Range(..) | CLhs::Span(..) => {
            let (a, b) = match &c.lhs {
                CLhs::Range(a, b) => (addr(m, a)?, addr(m, b)?),
                CLhs::Span(a, b) => (value(m, a)?, value(m, b)?),
                CLhs::Expr(_) => unreachable!(),
            };
            if b - a > 1_000_000 {
                return None;
            }
            Some((a..=b).all(|i| c.op.apply(m.at(i) as i64, want)))
        }
    }
}

/// Apply a compiled annotation. Returns false when the plain evaluator must take
/// over (a failed or unevaluable condition or mark); the machine is then unchanged.
#[inline]
pub fn apply(m: &mut Machine, a: &CAnn, undo: &mut Vec<(u32, Option<i64>)>) -> bool {
    if a.slow {
        return false;
    }
    match a.kind {
        AnnKind::Requires => return requires(m, a, undo),
        AnnKind::Ensures if m.cfg.asserts => {
            if !ensures_hold(m, a) {
                return false;
            }
            if !set_marks(m, a, undo) {
                return false;
            }
            m.frames.pop();
            return true;
        }
        _ => {}
    }
    if m.cfg.asserts {
        for c in &a.conds {
            if holds(m, c) != Some(true) {
                return false;
            }
        }
    }
    match a.marks.as_slice() {
        [] => true,
        [(s, None)] => {
            let p = m.ptr();
            m.marks.set_slot(*s, Some(p));
            m.last_mark = Some(*s);
            true
        }
        marks => {
            undo.clear();
            let last = m.last_mark;
            for (s, e) in marks {
                let v = match e {
                    None => Some(m.ptr()),
                    Some(e) => value(m, e),
                };
                let Some(v) = v else {
                    for (s, old) in undo.drain(..).rev() {
                        m.marks.set_slot(s, old);
                    }
                    m.last_mark = last;
                    return false;
                };
                undo.push((*s, m.marks.get_slot(*s)));
                m.marks.set_slot(*s, Some(v));
                m.last_mark = Some(*s);
            }
            true
        }
    }
}

/// `{requires}`: set its marks, check it, save the `old` values and the cells that
/// must not change. Leaves the machine as it was when anything fails.
fn requires(m: &mut Machine, a: &CAnn, undo: &mut Vec<(u32, Option<i64>)>) -> bool {
    let last = m.last_mark;
    if !set_marks(m, a, undo) {
        return false;
    }
    if !m.cfg.asserts {
        return true;
    }
    let back = |m: &mut Machine, undo: &mut Vec<(u32, Option<i64>)>| {
        for (s, old) in undo.drain(..).rev() {
            m.marks.set_slot(s, old);
        }
        m.last_mark = last;
        false
    };
    if !a.conds.iter().all(|c| holds(m, c) == Some(true)) {
        return back(m, undo);
    }
    let mut f = crate::machine::Frame::default();
    for e in &a.olds {
        match value(m, e) {
            Some(v) => f.olds.push(v),
            None => return back(m, undo),
        }
    }
    if let Some(mods) = &a.mods {
        let mut may: Vec<(i64, i64)> = Vec::with_capacity(mods.len());
        for (x, y) in mods {
            match (addr(m, x), addr(m, y)) {
                (Some(x), Some(y)) => may.push((x, y)),
                _ => return back(m, undo),
            }
        }
        for (x, y) in &a.keeps {
            let (Some(x), Some(y)) = (addr(m, x), addr(m, y)) else { return back(m, undo) };
            for i in x..=y.min(x + 100_000) {
                if !may.iter().any(|&(a, b)| a <= i && i <= b) && !f.keep.iter().any(|&(j, _)| j == i) {
                    f.keep.push((i, m.at(i)));
                }
            }
        }
    }
    m.frames.push(f);
    true
}

/// `{ensures}`: its conditions hold and no kept cell changed.
fn ensures_hold(m: &Machine, a: &CAnn) -> bool {
    if !a.conds.iter().all(|c| holds(m, c) == Some(true)) {
        return false;
    }
    match m.frames.last() {
        Some(f) => f.keep.iter().all(|&(i, v)| m.at(i) == v),
        None => true,
    }
}

/// Set an annotation's marks; on failure undo them and return false.
fn set_marks(m: &mut Machine, a: &CAnn, undo: &mut Vec<(u32, Option<i64>)>) -> bool {
    undo.clear();
    let last = m.last_mark;
    for (s, e) in &a.marks {
        let v = match e {
            None => Some(m.ptr()),
            Some(e) => value(m, e),
        };
        let Some(v) = v else {
            for (s, old) in undo.drain(..).rev() {
                m.marks.set_slot(s, old);
            }
            m.last_mark = last;
            return false;
        };
        undo.push((*s, m.marks.get_slot(*s)));
        m.marks.set_slot(*s, Some(v));
        m.last_mark = Some(*s);
    }
    true
}
