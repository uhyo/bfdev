//! The array method of `bfdev prove --method smt`, for code whose pointer moves by
//! an amount that depends on the data.
//!
//! The tape is an SMT array from positions to cells, and the pointer is a term. Loops
//! that move the pointer are handled by their `{invariant ...}` (with `decreases`), or,
//! for plain scans such as `[>]` and `[<<<]`, by a summary: the pointer ends at the
//! first zero cell along the way. Range conditions with expression ends (`@F:p-1`) and
//! `next0`/`prev0` become quantified formulas.
//!
//! It is used when the offset method cannot follow the code. The frame rule is the
//! same: every cell the code touches must be one the contract names, now possibly in a
//! range whose ends depend on the input.

use super::*;

/// A position: `base + off`, where base is an SMT term (the contract's start, or a
/// value the pointer took after a loop that moved it).
#[derive(Clone, PartialEq, Debug)]
struct Pt {
    base: String,
    off: i64,
}

#[derive(Clone)]
struct ASt {
    tape: String,
    ptr: Pt,
    marks: HashMap<String, Pt>,
}

pub(super) struct Arr<'a> {
    s: &'a Setup<'a>,
    sv: Solver,
    cw: u32,
    ew: u32,
    max: u64,
    wrap: bool,
    n: usize,
    hyps: Vec<String>,
    olds: Vec<Vec<String>>,
    p0: String,
    t0: String,
    inputs: Vec<(String, String)>,
    pub(super) vcs: usize,
    pub(super) used: Vec<Pos>,
    /// The frame: static offsets from the start, and spans (start, end) as terms.
    pts: BTreeSet<i64>,
    spans: Vec<(String, String)>,
    /// What the contract may change (None: every cell in the frame).
    mod_pts: Option<BTreeSet<i64>>,
    mod_spans: Vec<(String, String)>,
    /// While the frame itself is being worked out: next0/prev0 searches to check
    /// against it afterwards (start, step count, stride).
    pending: Option<Vec<(String, String, i64)>>,
    /// First-zero searches already made: (tape, start, stride) -> position.
    zeros: HashMap<(String, String, i64), String>,
    /// Limit what a moving loop may change to the cells its passes reach.
    narrow: bool,
    /// Whether some loop could have been limited that way.
    narrowable: bool,
    /// Commands left to follow pass by pass in loops without an invariant, for the
    /// whole proof (nested loops share it).
    unroll_left: usize,
}

/// Milliseconds per check in the running solver before it is retried in a fresh one.
const SESSION_MS: u64 = 4000;
/// Passes of a loop without an invariant that prove follows one by one.
const MAX_PASSES: usize = 64;
/// At most this many commands in all those passes, in one proof.
const MAX_UNROLLED_OPS: usize = 20000;

pub(super) fn smt_arr(s: &Setup, opt: &Options, o: &mut Outcome) {
    // First the cheaper encoding: a loop that moves the pointer may change any cell
    // the contract may change. When that is not enough, a second run limits each such
    // loop to the cells its passes can reach, which is more precise but often slower.
    if let Some(narrowable) = smt_arr_run(s, opt, o, false) {
        if narrowable && o.status != "proved" && !o.message.starts_with("cannot start the SMT solver") {
            // The coarse run's failure may come from what it forgot, so the narrow
            // run's answer is the one that counts.
            o.at = None;
            o.conditions = None;
            o.uses.clear();
            o.inputs.clear();
            o.state.clear();
            smt_arr_run(s, opt, o, true);
        }
    }
}

/// One run of the array method. Some(true) when a moving loop could be narrowed.
fn smt_arr_run(s: &Setup, opt: &Options, o: &mut Outcome, narrow: bool) -> Option<bool> {
    o.method = "smt";
    let sv = match Solver::start(&opt.solver, opt.emit.is_some(), None, opt.quick) {
        Ok(mut sv) => {
            if opt.quick.is_none() {
                let _ = sv.session_timeout(SESSION_MS);
            }
            sv
        }
        Err(e) => {
            o.message = e;
            return None;
        }
    };
    let Some(ew) = expr_width(s) else {
        o.message = "values in the conditions may grow beyond 62 bits, which prove does not handle".into();
        return None;
    };
    let mut z = Arr {
        s,
        sv,
        cw: s.cfg.cells,
        ew,
        max: s.cfg.mask() as u64,
        wrap: s.cfg.overflow == Overflow::Wrap,
        n: 0,
        hyps: Vec::new(),
        olds: Vec::new(),
        p0: String::new(),
        t0: String::new(),
        inputs: Vec::new(),
        vcs: 0,
        used: Vec::new(),
        pts: s.frame.keys().copied().collect(),
        spans: Vec::new(),
        mod_pts: s.modifies.clone(),
        mod_spans: Vec::new(),
        pending: None,
        zeros: HashMap::new(),
        narrow,
        narrowable: false,
        unroll_left: MAX_UNROLLED_OPS,
    };
    let r = z.run();
    if let (Some(dir), Some(log)) = (&opt.emit, z.sv.log.as_ref()) {
        let _ = std::fs::create_dir_all(dir);
        let stem = std::path::Path::new(&s.p.name).file_stem().map(|x| x.to_string_lossy().to_string()).unwrap_or_default();
        let tag = if narrow { "-narrow" } else { "" };
        let _ = std::fs::write(dir.join(format!("{stem}-{}-{}-arrays{tag}.smt2", s.req.pos.line, s.req.pos.col)), log);
    }
    finish(o, r, z.vcs, &z.used);
    Some(z.narrowable)
}

/// Fill in an outcome from an SMT run (shared with the offset method's wording).
fn finish(o: &mut Outcome, r: Result<(), Stop>, vcs: usize, used: &[Pos]) {
    o.conditions = Some(vcs);
    o.uses = used.to_vec();
    match r {
        Ok(()) => {
            o.status = "proved";
            o.message = format!("an SMT solver showed all {vcs} conditions for every input");
            if !used.is_empty() {
                let at: Vec<String> = used.iter().map(|p| format!("{}:{}", p.line, p.col)).collect();
                let many = at.len() > 1;
                o.message += &format!(
                    ", using the contract{} at {} for the code {}",
                    if many { "s" } else { "" },
                    at.join(", "),
                    if many { "they cover" } else { "it covers" }
                );
            }
        }
        Err(Stop::Fail { msg, at, inputs, state }) => {
            o.status = "failed";
            o.message = if inputs.is_empty() { msg } else { format!("{msg}; for example with inputs {}", show(&inputs)) };
            o.at = at;
            o.inputs = inputs;
            o.state = state;
        }
        Err(Stop::Unknown { msg, at }) => {
            o.status = "unknown";
            o.message = msg;
            o.at = at;
        }
    }
}

impl<'a> Arr<'a> {
    fn esort(&self) -> String {
        format!("(_ BitVec {})", self.ew)
    }
    fn csort(&self) -> String {
        format!("(_ BitVec {})", self.cw)
    }
    fn asort(&self) -> String {
        format!("(Array {} {})", self.esort(), self.csort())
    }
    fn io(&self, e: String) -> Stop {
        Stop::Unknown { msg: e, at: None }
    }
    fn fresh(&mut self, prefix: &str, sort: &str) -> Result<String, Stop> {
        self.n += 1;
        let name = format!("{prefix}{}", self.n);
        self.sv.send(&format!("(declare-const {name} {sort})")).map_err(|e| self.io(e))?;
        Ok(name)
    }
    fn def(&mut self, term: String, sort: &str) -> Result<String, Stop> {
        if !term.starts_with('(') {
            return Ok(term);
        }
        self.n += 1;
        let name = format!("t{}", self.n);
        self.sv.send(&format!("(define-fun {name} () {sort} {term})")).map_err(|e| self.io(e))?;
        Ok(name)
    }
    fn e(&self, v: i64) -> String {
        bv(v as i128, self.ew)
    }
    fn zext(&self, t: &str) -> String {
        format!("((_ zero_extend {}) {t})", self.ew - self.cw)
    }
    fn pos(&self, p: &Pt) -> String {
        if p.off == 0 { p.base.clone() } else { format!("(bvadd {} {})", p.base, self.e(p.off)) }
    }
    fn le(&self, a: &str, b: &str) -> String {
        format!("(bvsle {a} {b})")
    }
    fn qvar(&mut self) -> String {
        self.n += 1;
        format!("q{}", self.n)
    }

    /// `x` is a cell the contract names.
    fn in_frame(&self, x: &str) -> String {
        let mut parts = Vec::new();
        let pts: Vec<i64> = self.pts.iter().copied().collect();
        let mut k = 0;
        while k < pts.len() {
            let mut e = k;
            while e + 1 < pts.len() && pts[e + 1] == pts[e] + 1 {
                e += 1;
            }
            let lo = format!("(bvadd {} {})", self.p0, self.e(pts[k]));
            let hi = format!("(bvadd {} {})", self.p0, self.e(pts[e]));
            parts.push(if k == e { format!("(= {x} {lo})") } else { format!("(and {} {})", self.le(&lo, x), self.le(x, &hi)) });
            k = e + 1;
        }
        for (a, b) in &self.spans {
            parts.push(format!("(and {} {})", self.le(a, x), self.le(x, b)));
        }
        match parts.len() {
            0 => "false".into(),
            1 => parts.pop().unwrap(),
            _ => format!("(or {})", parts.join(" ")),
        }
    }

    /// `x` is a cell the contract may change.
    /// The cells the contract may change, when they are a fixed list (no spans).
    fn static_mods(&self) -> Option<Vec<i64>> {
        match &self.mod_pts {
            Some(m) if self.mod_spans.is_empty() => Some(m.iter().copied().collect()),
            None if self.spans.is_empty() => Some(self.pts.iter().copied().collect()),
            _ => None,
        }
    }

    fn in_mods(&self, x: &str) -> String {
        let Some(m) = &self.mod_pts else { return self.in_frame(x) };
        let mut parts: Vec<String> = m.iter().map(|o| format!("(= {x} (bvadd {} {}))", self.p0, self.e(*o))).collect();
        for (a, b) in &self.mod_spans {
            parts.push(format!("(and {} {})", self.le(a, x), self.le(x, b)));
        }
        match parts.len() {
            0 => "false".into(),
            1 => parts.pop().unwrap(),
            _ => format!("(or {})", parts.join(" ")),
        }
    }

    fn vc(&mut self, goal: &str, what: impl Into<String>, at: Pos, st: &ASt) -> Result<(), Stop> {
        let offs: Vec<i64> = self.s.frame.keys().copied().collect();
        let mut terms: Vec<String> = self.inputs.iter().map(|(_, t)| t.clone()).collect();
        let now: Vec<String> = offs.iter().map(|o| format!("(select {} (bvadd {} {}))", st.tape, self.p0, self.e(*o))).collect();
        terms.extend(now.iter().cloned());
        match self.sv.check(&self.hyps, goal, &terms).map_err(|e| self.io(e))? {
            Answer::Valid => {
                self.vcs += 1;
                Ok(())
            }
            Answer::Counter(v) => {
                let n = self.inputs.len();
                let mut inputs = Vec::new();
                let mut state = Vec::new();
                for (k, off) in offs.iter().enumerate() {
                    let name = self.s.frame[off].clone();
                    let (i, x) = (v.get(k).copied().unwrap_or(0) as i64, v.get(n + k).copied().unwrap_or(0) as i64);
                    let fixed = self.s.pinned.get(off) == Some(&i);
                    if !fixed {
                        inputs.push(Value { name: name.clone(), value: i });
                    }
                    if !(fixed && i == x) {
                        state.push(Value { name, value: x });
                    }
                }
                if state.iter().all(|s| inputs.iter().any(|i| i.name == s.name && i.value == s.value)) {
                    state.clear();
                }
                Err(Stop::Fail { msg: what.into(), at: Some(at), inputs, state })
            }
            Answer::Unknown(m) => Err(Stop::Unknown { msg: format!("{}: {m}", what.into()), at: Some(at) }),
        }
    }

    /// The cell at `p` may be touched: it is one the contract names.
    fn check_frame(&mut self, p: &Pt, at: Pos, what: &str, st: &ASt) -> Result<(), Stop> {
        if p.base == self.p0 && self.pts.contains(&p.off) {
            return Ok(());
        }
        let x = self.pos(p);
        let goal = self.in_frame(&x);
        let label = if p.base == self.p0 {
            self.s.label(p.off)
        } else {
            // Where the pointer may be: ask the solver for one such place, to name it.
            let off = format!("(bvsub {x} {})", self.p0);
            match self.sv.check(&self.hyps, &goal, &[off]).map_err(|e| self.io(e))? {
                Answer::Valid => {
                    self.vcs += 1;
                    return Ok(());
                }
                Answer::Counter(v) if !v.is_empty() => {
                    let half = 1i128 << (self.ew - 1);
                    let o = if v[0] >= half { v[0] - 2 * half } else { v[0] };
                    self.s.label(o as i64)
                }
                _ => "a cell".to_string(),
            }
        };
        self.vc(&goal, format!("{what} {label}, which the contract may not name (add it to the requires, or to modifies)"), at, st)
    }

    fn rd(&mut self, st: &ASt, p: &Pt, at: Pos, what: &str) -> Result<String, Stop> {
        self.check_frame(p, at, what, st)?;
        let x = self.pos(p);
        let cs = self.csort();
        self.def(format!("(select {} {x})", st.tape), &cs)
    }

    fn wr(&mut self, st: &mut ASt, p: &Pt, v: String) -> Result<(), Stop> {
        let x = self.pos(p);
        let a = self.asort();
        st.tape = self.def(format!("(store {} {x} {v})", st.tape), &a)?;
        Ok(())
    }

    fn addr(&self, a: &Addr, st: &ASt, at: Pos) -> Result<Pt, Stop> {
        fn go(z: &Arr, a: &Addr, st: &ASt, at: Pos, depth: u32) -> Result<Pt, Stop> {
            match &a.base {
                Base::Abs => match z.s.abs {
                    Some(p0) => Ok(Pt { base: z.p0.clone(), off: a.off - p0 }),
                    None => Err(unknown(format!("@{} is a fixed cell, but the contract starts at a mark", a.off), at)),
                },
                Base::Ptr => Ok(Pt { base: st.ptr.base.clone(), off: st.ptr.off + a.off }),
                Base::Name(n) => {
                    if let Some(m) = st.marks.get(n) {
                        return Ok(Pt { base: m.base.clone(), off: m.off + a.off });
                    }
                    match z.s.names.get(n) {
                        Some(t) if depth < 8 => go(z, t, st, at, depth + 1).map(|p| Pt { base: p.base, off: p.off + a.off }),
                        _ => Err(unknown(format!("`{n}` is not known here"), at)),
                    }
                }
            }
        }
        go(self, a, st, at, 0)
    }

    /// A position given as an expression (p, F+2, next0(F), ...) as a Pt when it has a
    /// simple shape, else as a term with offset 0.
    fn pos_of(&mut self, e: &Expr, st: &ASt, at: Pos) -> Result<Pt, Stop> {
        match e {
            Expr::Ptr => Ok(st.ptr.clone()),
            Expr::Pos(a) => self.addr(a, st, at),
            Expr::Name(n) if !self.s.names.contains_key(n) => {
                st.marks.get(n).cloned().ok_or_else(|| unknown(format!("`{n}` is not known here"), at))
            }
            Expr::Bin(op @ (BinOp::Add | BinOp::Sub), a, b) if b.constant().is_some() => {
                let k = b.constant().unwrap();
                let p = self.pos_of(a, st, at)?;
                Ok(Pt { base: p.base, off: if *op == BinOp::Add { p.off + k } else { p.off - k } })
            }
            e => {
                let t = self.term(e, st, at)?;
                let es = self.esort();
                Ok(Pt { base: self.def(t, &es)?, off: 0 })
            }
        }
    }

    fn term(&mut self, e: &Expr, st: &ASt, at: Pos) -> Result<String, Stop> {
        let w = self.ew;
        Ok(match e {
            Expr::Int(v) => bv(*v as i128, w),
            Expr::Ptr => self.pos(&st.ptr),
            Expr::Cell => {
                let c = self.rd(st, &st.ptr.clone(), at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::At(a) => {
                let p = self.addr(a, st, at)?;
                let c = self.rd(st, &p, at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::Name(n) => {
                if let Some(a) = self.s.names.get(n).cloned() {
                    let p = self.addr(&a, st, at)?;
                    let c = self.rd(st, &p, at, "an annotation reads")?;
                    self.zext(&c)
                } else if let Some(m) = st.marks.get(n) {
                    self.pos(m)
                } else {
                    return Err(unknown(format!("`{n}` is not known here"), at));
                }
            }
            Expr::Pos(a) => {
                let p = self.addr(a, st, at)?;
                self.pos(&p)
            }
            Expr::AtPos(x) => {
                let p = self.pos_of(x, st, at)?;
                let c = self.rd(st, &p, at, "an annotation reads")?;
                self.zext(&c)
            }
            Expr::Next0(x) | Expr::Prev0(x) => {
                let a = self.term(x, st, at)?;
                let es = self.esort();
                let a = self.def(a, &es)?;
                self.first_zero(&a, if matches!(e, Expr::Next0(_)) { 1 } else { -1 }, st, at)?
            }
            Expr::Neg(x) => format!("(bvneg {})", self.term(x, st, at)?),
            Expr::Bin(op, a, b) => {
                let pow2 = |m: i64| m > 0 && (m as u64).is_power_of_two() && (m as u64).trailing_zeros() < w;
                if *op == BinOp::Mod && b.constant().is_some_and(pow2) {
                    let k = (b.constant().unwrap() as u64).trailing_zeros();
                    if k == 0 {
                        return Ok(bv(0, w));
                    }
                    let t = self.term(a, st, at)?;
                    return Ok(format!("((_ zero_extend {}) ((_ extract {} 0) {t}))", w - k, k - 1));
                }
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                match op {
                    BinOp::Add => format!("(bvadd {x} {y})"),
                    BinOp::Sub => format!("(bvsub {x} {y})"),
                    BinOp::Mul => format!("(bvmul {x} {y})"),
                    BinOp::Div | BinOp::Mod => {
                        let es = self.esort();
                        let x = self.def(x, &es)?;
                        let y = self.def(y, &es)?;
                        let z = bv(0, w);
                        self.vc(&format!("(distinct {y} {z})"), "division by zero", at, st)?;
                        let q = self.def(format!("(bvsdiv {x} {y})"), &es)?;
                        let r = self.def(format!("(bvsrem {x} {y})"), &es)?;
                        let one = bv(1, w);
                        let neg = format!("(bvslt {r} {z})");
                        let pos = format!("(bvsgt {y} {z})");
                        if *op == BinOp::Div {
                            format!("(ite {neg} (ite {pos} (bvsub {q} {one}) (bvadd {q} {one})) {q})")
                        } else {
                            format!("(ite {neg} (ite {pos} (bvadd {r} {y}) (bvsub {r} {y})) {r})")
                        }
                    }
                }
            }
            Expr::Cmp(op, a, b) => {
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                format!("(ite {} {} {})", smt_cmp(*op, &x, &y), bv(1, w), bv(0, w))
            }
            Expr::Ite(c, a, b) => {
                let t = self.test(c, st, at)?;
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                format!("(ite {t} {x} {y})")
            }
            Expr::OldRef(k) => match self.olds.last().and_then(|o| o.get(*k as usize)) {
                Some(t) => t.clone(),
                None => return Err(unknown("old(...) has no saved value here", at)),
            },
            Expr::Old(_) => return Err(unknown("old(...) is only allowed inside a contract", at)),
            Expr::Steps | Expr::Out | Expr::Read | Expr::Last => {
                return Err(unknown("prove --method smt cannot reason about steps, out, read or last; use --method exhaustive", at))
            }
        })
    }

    /// The first zero cell from `a` in steps of `k` (next0: k=1, prev0: k=-1, a scan
    /// loop: its stride). A real tape is zero beyond the cells in use, so one exists;
    /// the cells on the way must be ones the contract names.
    fn first_zero(&mut self, a: &str, k: i64, st: &ASt, at: Pos) -> Result<String, Stop> {
        let key = (st.tape.clone(), a.to_string(), k);
        if let Some(z) = self.zeros.get(&key) {
            return Ok(z.clone());
        }
        let es = self.esort();
        let zero = bv(0, self.cw);
        let lim = self.e(self.s.cfg.tape_limit as i64);
        let z = self.fresh("z", &es)?;
        self.hyps.push(format!("(= (select {} {z}) {zero})", st.tape));
        let i = self.qvar();
        if k.abs() == 1 {
            // Stated over positions, so the solver can match it against cells directly.
            let (lo, hi) = if k > 0 { (a.to_string(), z.clone()) } else { (z.clone(), a.to_string()) };
            self.hyps.push(format!("(and (bvsle {lo} {hi}) (bvsle (bvsub {hi} {lo}) {lim}))"));
            let inside = if k > 0 { format!("(and (bvsle {lo} {i}) (bvslt {i} {hi}))") } else { format!("(and (bvslt {lo} {i}) (bvsle {i} {hi}))") };
            self.hyps.push(format!("(forall (({i} {es})) (=> {inside} (distinct (select {} {i}) {zero})))", st.tape));
        } else {
            let m = self.fresh("m", &es)?;
            self.hyps.push(format!("(and (bvsle {} {m}) (bvsle {m} {lim}) (= {z} (bvadd {a} (bvmul {m} {}))))", self.e(0), self.e(k)));
            self.hyps.push(format!(
                "(forall (({i} {es})) (=> (and (bvsle {} {i}) (bvslt {i} {m})) (distinct (select {} (bvadd {a} (bvmul {i} {}))) {zero})))",
                self.e(0),
                st.tape,
                self.e(k)
            ));
        }
        self.zeros.insert(key, z.clone());
        if let Some(p) = self.pending.as_mut() {
            p.push((a.to_string(), z.clone(), k));
            return Ok(z);
        }
        self.check_search(a, &z, k, at, st)?;
        Ok(z)
    }

    /// Every cell a search from `a` to `z` (stride k) looks at is one the contract names.
    fn check_search(&mut self, a: &str, z: &str, k: i64, at: Pos, st: &ASt) -> Result<(), Stop> {
        let es = self.esort();
        let i = self.qvar();
        let (lo, hi) = if k > 0 { (a, z) } else { (z, a) };
        let inf = self.in_frame(&i);
        let goal = format!("(forall (({i} {es})) (=> (and (bvsle {lo} {i}) (bvsle {i} {hi})) {inf}))");
        self.vc(&goal, "looking for the next zero cell may pass cells the contract does not name", at, st)
    }

    /// A condition; ranges become quantified formulas (or a list when short and fixed).
    /// An expression as an SMT boolean: true when it is non-zero.
    fn test(&mut self, e: &Expr, st: &ASt, at: Pos) -> Result<String, Stop> {
        Ok(match e {
            Expr::Int(v) => (if *v != 0 { "true" } else { "false" }).into(),
            Expr::Cmp(op, a, b) => {
                let (x, y) = (self.term(a, st, at)?, self.term(b, st, at)?);
                smt_cmp(*op, &x, &y)
            }
            Expr::Ite(c, a, b) => format!("(ite {} {} {})", self.test(c, st, at)?, self.test(a, st, at)?, self.test(b, st, at)?),
            _ => {
                let t = self.term(e, st, at)?;
                format!("(not (= {t} {}))", bv(0, self.ew))
            }
        })
    }

    fn cond(&mut self, c: &Cond, st: &ASt, at: Pos, check_reads: bool) -> Result<String, Stop> {
        if let (Lhs::Expr(e @ Expr::Ite(..)), CmpOp::Ne, Expr::Int(0)) = (&c.lhs, c.op, &c.rhs) {
            return self.test(e, st, at);
        }
        let r = self.term(&c.rhs, st, at)?;
        let es = self.esort();
        let r = self.def(r, &es)?;
        let (a, b) = match &c.lhs {
            Lhs::Expr(e) => {
                let l = self.term(e, st, at)?;
                return Ok(smt_cmp(c.op, &l, &r));
            }
            Lhs::Range(a, b) => (self.addr(a, st, at)?, self.addr(b, st, at)?),
            Lhs::Span(a, b) => (self.pos_of(a, st, at)?, self.pos_of(b, st, at)?),
        };
        if a.base == b.base && b.off - a.off <= 64 {
            if b.off < a.off {
                return Ok("true".into());
            }
            let mut parts = Vec::new();
            for o in a.off..=b.off {
                let p = Pt { base: a.base.clone(), off: o };
                let v = if check_reads {
                    self.rd(st, &p, at, "an annotation reads")?
                } else {
                    let x = self.pos(&p);
                    format!("(select {} {x})", st.tape)
                };
                parts.push(smt_cmp(c.op, &self.zext(&v), &r));
            }
            return Ok(if parts.len() == 1 { parts.pop().unwrap() } else { format!("(and {})", parts.join(" ")) });
        }
        let (xa, xb) = (self.pos(&a), self.pos(&b));
        let (xa, xb) = (self.def(xa, &es)?, self.def(xb, &es)?);
        let i = self.qvar();
        if check_reads {
            let inf = self.in_frame(&i);
            let goal = format!("(forall (({i} {es})) (=> (and (bvsle {xa} {i}) (bvsle {i} {xb})) {inf}))");
            self.vc(&goal, format!("`{}` reads cells the contract may not name", c.text), at, st)?;
        }
        let cell = self.zext(&format!("(select {} {i})", st.tape));
        Ok(format!("(forall (({i} {es})) (=> (and (bvsle {xa} {i}) (bvsle {i} {xb})) {}))", smt_cmp(c.op, &cell, &r)))
    }

    fn set_marks(&mut self, ann: &Annotation, st: &mut ASt) -> Result<(), Stop> {
        for (n, e) in &ann.marks {
            let p = match e {
                None => st.ptr.clone(),
                Some(e) => self.pos_of(e, st, ann.pos)?,
            };
            st.marks.insert(n.clone(), p);
        }
        Ok(())
    }

    fn run(&mut self) -> Result<(), Stop> {
        let s = self.s;
        let es = self.esort();
        let a = self.asort();
        self.t0 = self.fresh("T", &a)?;
        match s.abs {
            Some(p0) => self.p0 = self.e(p0),
            None => {
                self.p0 = self.fresh("p", &es)?;
                let lim = self.e(s.cfg.tape_limit as i64);
                self.hyps.push(format!("(and (bvsle {} {}) (bvsle {} {lim}))", self.e(0), self.p0, self.p0));
            }
        }
        let mut st = ASt { tape: self.t0.clone(), ptr: Pt { base: self.p0.clone(), off: 0 }, marks: HashMap::new() };
        for (n, o) in &s.marks {
            st.marks.insert(n.clone(), Pt { base: self.p0.clone(), off: *o });
        }
        for (off, label) in &s.frame {
            self.inputs.push((label.clone(), format!("(select {} (bvadd {} {}))", self.t0, self.p0, self.e(*off))));
        }
        // Ranges named by the requires and modifies, with ends evaluated now.
        self.pending = Some(Vec::new());
        for (x, y) in s.spans.clone().iter().chain(s.mod_spans.clone().iter()) {
            let (px, py) = (self.pos_of(x, &st, s.req.pos)?, self.pos_of(y, &st, s.req.pos)?);
            let (tx, ty) = (self.pos(&px), self.pos(&py));
            let (tx, ty) = (self.def(tx, &es)?, self.def(ty, &es)?);
            self.spans.push((tx, ty));
        }
        for (x, y) in &s.mod_spans {
            let (px, py) = (self.pos_of(x, &st, s.req.pos)?, self.pos_of(y, &st, s.req.pos)?);
            let (tx, ty) = (self.pos(&px), self.pos(&py));
            self.mod_spans.push((tx, ty));
        }
        if !s.mod_spans.is_empty() && self.mod_pts.is_none() {
            self.mod_pts = Some(BTreeSet::new());
        }
        for (a, z, k) in self.pending.take().unwrap_or_default() {
            self.check_search(&a, &z, k, s.req.pos, &st)?;
        }
        for c in &s.req.conds {
            let t = self.cond(c, &st, s.req.pos, false)?;
            self.hyps.push(t);
        }
        let mut olds = Vec::new();
        for e in &s.req.olds {
            let t = self.term(e, &st, s.req.pos)?;
            olds.push(self.def(t, &es)?);
        }
        self.olds.push(olds);
        self.exec(s.c.start + 1, s.c.end, &mut st)?;
        let at = s.ens.pos;
        for c in &s.ens.conds {
            let g = self.cond(c, &st, at, true)?;
            self.vc(&g, format!("the ensures may fail: `{}`", c.text), at, &st)?;
        }
        if let (Some(m), true, true) = (&self.mod_pts, self.mod_spans.is_empty(), self.spans.is_empty()) {
            // A fixed list of cells: check each one the contract keeps, no quantifier.
            let keep: Vec<i64> = self.pts.iter().copied().filter(|o| !m.contains(o)).collect();
            if !keep.is_empty() {
                let parts: Vec<String> = keep
                    .iter()
                    .map(|o| {
                        let x = format!("(bvadd {} {})", self.p0, self.e(*o));
                        format!("(= (select {} {x}) (select {} {x}))", st.tape, self.t0)
                    })
                    .collect();
                let g = if parts.len() == 1 { parts[0].clone() } else { format!("(and {})", parts.join(" ")) };
                self.vc(&g, "a cell the contract names but does not list in modifies may change", at, &st)?;
            }
        } else if s.modifies.is_some() || !s.mod_spans.is_empty() {
            let i = self.qvar();
            let (inf, inm) = (self.in_frame(&i), self.in_mods(&i));
            let g = format!("(forall (({i} {es})) (=> (and {inf} (not {inm})) (= (select {} {i}) (select {} {i}))))", st.tape, self.t0);
            self.vc(&g, "a cell the contract names but does not list in modifies may change", at, &st)?;
        }
        Ok(())
    }

    fn exec(&mut self, from: usize, to: usize, st: &mut ASt) -> Result<(), Stop> {
        let p = self.s.p;
        let mut i = from;
        while i < to {
            let op = p.ops[i];
            match op.kind {
                OpKind::Cmd(Cmd::Inc | Cmd::Dec) => {
                    let mut j = i;
                    let (mut d, mut hi, mut lo) = (0i64, 0i64, 0i64);
                    let mut checked = !self.wrap;
                    while j < to {
                        match p.ops[j].kind {
                            OpKind::Cmd(Cmd::Inc) => d += 1,
                            OpKind::Cmd(Cmd::Dec) => d -= 1,
                            _ => break,
                        }
                        checked |= p.is_checked(j);
                        hi = hi.max(d);
                        lo = lo.min(d);
                        j += 1;
                    }
                    let ptr = st.ptr.clone();
                    let c = self.rd(st, &ptr, op.pos, "changes")?;
                    if checked {
                        let mut parts = vec!["true".to_string()];
                        if hi > 0 {
                            parts.push(if hi as u64 > self.max { "false".into() } else { format!("(bvule {c} {})", bv((self.max as i64 - hi) as i128, self.cw)) });
                        }
                        if lo < 0 {
                            parts.push(if (-lo) as u64 > self.max { "false".into() } else { format!("(bvuge {c} {})", bv(-lo as i128, self.cw)) });
                        }
                        self.vc(&format!("(and {})", parts.join(" ")), "a cell may overflow or underflow here (wrapping is off)", op.pos, st)?;
                    }
                    let cs = self.csort();
                    let v = self.def(format!("(bvadd {c} {})", bv(d as i128, self.cw)), &cs)?;
                    self.wr(st, &ptr, v)?;
                    i = j;
                    continue;
                }
                OpKind::Cmd(Cmd::Left) => st.ptr.off -= 1,
                OpKind::Cmd(Cmd::Right) => st.ptr.off += 1,
                OpKind::Cmd(Cmd::Out) => {
                    let ptr = st.ptr.clone();
                    self.rd(st, &ptr, op.pos, "outputs")?;
                }
                OpKind::Cmd(Cmd::In) => return Err(unknown("prove does not support `,` yet", op.pos)),
                OpKind::Marker => {}
                OpKind::Assert(a) if p.annots[a as usize].kind == AnnKind::Requires => {
                    let ci = p.contracts.iter().position(|c| c.requires == a).ok_or_else(|| unknown("unmatched {requires}", op.pos))?;
                    self.call(ci, st)?;
                    i = p.contracts[ci].end + 1;
                    continue;
                }
                OpKind::Assert(a) => {
                    let ann = &p.annots[a as usize];
                    for c in &ann.conds {
                        let g = self.cond(c, st, ann.pos, true)?;
                        self.vc(&g, format!("the assertion may fail: `{}`", c.text), ann.pos, st)?;
                        self.hyps.push(g);
                    }
                    self.set_marks(ann, st)?;
                }
                OpKind::Cmd(Cmd::Open) => {
                    self.exec_loop(i, st)?;
                    i = p.jump[i] as usize + 1;
                    continue;
                }
                OpKind::Cmd(Cmd::Close) => return Err(unknown("unbalanced `]`", op.pos)),
            }
            i += 1;
        }
        Ok(())
    }

    /// Cells a loop body may write (offsets from where it starts) and how far it moves
    /// the pointer, when that is the same on every pass; None otherwise.
    fn shape(&self, from: usize, to: usize) -> Option<(BTreeSet<i64>, i64)> {
        let p = self.s.p;
        let mut off = 0i64;
        let mut stack: Vec<i64> = Vec::new();
        let mut out = BTreeSet::new();
        let mut i = from;
        while i < to {
            if let OpKind::Assert(a) = p.ops[i].kind {
                if let Some(ci) = p.contracts.iter().position(|c| c.requires == a) {
                    let c = &p.contracts[ci];
                    let inner = Setup::new(p, c, &self.s.cfg).ok()?;
                    if inner.abs.is_some() || !inner.spans.is_empty() || !inner.mod_spans.is_empty() {
                        return None;
                    }
                    let cells: Vec<i64> = match &inner.modifies {
                        Some(m) => m.iter().copied().collect(),
                        None => inner.frame.keys().copied().collect(),
                    };
                    out.extend(cells.iter().map(|o| off + o));
                    let ens = &p.annots[c.ensures as usize];
                    let end = ens.conds.iter().find_map(|c| match (&c.lhs, c.op) {
                        (Lhs::Expr(Expr::Ptr), CmpOp::Eq) => inner.position(&c.rhs, 0).ok(),
                        _ => None,
                    })?;
                    off += end;
                    i = c.end + 1;
                    continue;
                }
            }
            match p.ops[i].kind {
                OpKind::Cmd(Cmd::Inc | Cmd::Dec | Cmd::In) => {
                    out.insert(off);
                }
                OpKind::Cmd(Cmd::Left) => off -= 1,
                OpKind::Cmd(Cmd::Right) => off += 1,
                OpKind::Cmd(Cmd::Open) => stack.push(off),
                OpKind::Cmd(Cmd::Close) => {
                    if stack.pop()? != off {
                        return None;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        Some((out, off))
    }

    fn exec_loop(&mut self, i: usize, st: &mut ASt) -> Result<(), Stop> {
        let p = self.s.p;
        let j = p.jump[i] as usize;
        let pos = p.ops[i].pos;
        if let Some(OpKind::Assert(a)) = p.ops.get(i + 1).map(|o| o.kind) {
            let inv = &p.annots[a as usize];
            if inv.kind == AnnKind::Invariant {
                return self.invariant_loop(i, j, inv, st);
            }
        }
        let ptr = st.ptr.clone();
        let c0 = self.rd(st, &ptr, pos, "the loop tests")?;
        let checked = !self.wrap || (i..=j).any(|k| p.is_checked(k));
        // [->+<] and friends.
        let mut off = 0;
        let mut d: BTreeMap<i64, i64> = BTreeMap::new();
        let mut moves_only = true;
        let mut simple = true;
        for k in i + 1..j {
            match p.ops[k].kind {
                OpKind::Cmd(Cmd::Inc) => {
                    *d.entry(off).or_default() += 1;
                    moves_only = false;
                }
                OpKind::Cmd(Cmd::Dec) => {
                    *d.entry(off).or_default() -= 1;
                    moves_only = false;
                }
                OpKind::Cmd(Cmd::Left) => off -= 1,
                OpKind::Cmd(Cmd::Right) => off += 1,
                OpKind::Marker => {}
                _ => {
                    simple = false;
                    moves_only = false;
                }
            }
        }
        if simple && moves_only && off != 0 {
            // [>], [<<]: the pointer stops at the first zero cell along the way.
            let a = self.pos(&ptr);
            let es = self.esort();
            let a = self.def(a, &es)?;
            let z = self.first_zero(&a, off, st, pos)?;
            st.ptr = Pt { base: z, off: 0 };
            return Ok(());
        }
        if simple && off == 0 && matches!(d.get(&0), Some(-1) | Some(1)) && !(checked && d[&0] == 1) {
            let cs = self.csort();
            let k = if d[&0] == -1 { c0.clone() } else { self.def(format!("(bvneg {c0})"), &cs)? };
            let ww = self.cw * 2 + 4;
            for (&o, &dv) in &d {
                if o == 0 {
                    continue;
                }
                let tp = Pt { base: ptr.base.clone(), off: ptr.off + o };
                let v = self.rd(st, &tp, pos, "the loop changes")?;
                if checked {
                    let zx = |t: &str| format!("((_ zero_extend {}) {t})", ww - self.cw);
                    let r = format!("(bvadd {} (bvmul {} {}))", zx(&v), zx(&k), bv(dv as i128, ww));
                    let g = format!("(and (bvsge {r} {}) (bvsle {r} {}))", bv(0, ww), bv(self.max as i128, ww));
                    self.vc(&g, "a cell may overflow or underflow in this loop (wrapping is off)", pos, st)?;
                }
                let t = self.def(format!("(bvadd {v} (bvmul {k} {}))", bv(dv as i128, self.cw)), &cs)?;
                self.wr(st, &tp, t)?;
            }
            self.wr(st, &ptr, bv(0, self.cw))?;
            return Ok(());
        }
        // Otherwise run the loop pass by pass, each pass guarded by its cell being
        // non-zero, until the solver shows that the cell is 0: an "if" stops after one
        // pass, `>+<[>-]>[...]` after one each, a counter set to 48 after 48.
        self.unroll(i, j, st)
    }

    fn unroll(&mut self, i: usize, j: usize, st: &mut ASt) -> Result<(), Stop> {
        let p = self.s.p;
        let pos = p.ops[i].pos;
        let body = (j - i - 1).max(1);
        // Two passes settle an "if" and the if-zero idiom. Beyond that, go on only
        // when the loop's cell starts at most MAX_PASSES, like a counter set to 48;
        // a loop that runs as often as an input says needs an invariant instead.
        let x = self.pos(&st.ptr);
        let c_entry = format!("(select {} {x})", st.tape);
        let limit = MAX_PASSES;
        let z = bv(0, self.cw);
        let (a, es) = (self.asort(), self.esort());
        for k in 0..=limit {
            let x = self.pos(&st.ptr);
            let c = format!("(select {} {x})", st.tape);
            // Passes after the loop has stopped change nothing, so asking whether it has
            // stopped only after 1, 2, 4, 8, ... passes is enough, and much cheaper.
            if k.is_power_of_two() || k == limit {
                let done = self.sv.check(&self.hyps, &format!("(= {c} {z})"), &[]).map_err(|e| self.io(e))?;
                if matches!(done, Answer::Valid) {
                    return Ok(());
                }
                if k == limit {
                    break;
                }
                if k == 2 {
                    let g = format!("(bvule {c_entry} {})", bv(MAX_PASSES as i128, self.cw));
                    let small = self.sv.check(&self.hyps, &g, &[]).map_err(|e| self.io(e))?;
                    if !matches!(small, Answer::Valid) {
                        break;
                    }
                }
            }
            if self.unroll_left < body {
                break;
            }
            self.unroll_left -= body;
            let c = self.def(c, &self.csort())?;
            let taken = format!("(distinct {c} {z})");
            let saved = self.hyps.len();
            self.hyps.push(taken.clone());
            let mut sb = st.clone();
            self.exec(i + 1, j, &mut sb)?;
            // Facts the pass added (an inner contract's ensures, say) hold when it ran.
            let added: Vec<String> = self.hyps[saved + 1..].iter().map(|h| format!("(=> {taken} {h})")).collect();
            self.hyps.truncate(saved);
            self.hyps.extend(added);
            st.tape = self.def(format!("(ite {taken} {} {})", sb.tape, st.tape), &a)?;
            if sb.ptr != st.ptr {
                let (y, x) = (self.pos(&sb.ptr), self.pos(&st.ptr));
                let b = self.def(format!("(ite {taken} {y} {x})"), &es)?;
                st.ptr = Pt { base: b, off: 0 };
            }
            st.marks.retain(|n, v| sb.marks.get(n) == Some(v));
        }
        Err(unknown(
            format!(
                "the loop at {}:{} needs an {{invariant ...}} right after its `[`{}: prove cannot tell how many times it runs",
                pos.line,
                pos.col,
                if self.shape(i + 1, j).is_some_and(|(_, d)| d != 0) { " with `decreases`" } else { "" }
            ),
            pos,
        ))
    }

    /// The state after any number of passes: the cells the body may write get unknown
    /// values, and for a loop that moves the pointer, the pointer too.
    fn havoc(&mut self, st: &ASt, shape: &Option<(BTreeSet<i64>, i64)>, body_marks: &[String]) -> Result<ASt, Stop> {
        let mut h = st.clone();
        for n in body_marks {
            h.marks.remove(n);
        }
        match shape {
            Some((w, 0)) => {
                let cs = self.csort();
                for o in w {
                    let v = self.fresh("h", &cs)?;
                    let p = Pt { base: st.ptr.base.clone(), off: st.ptr.off + o };
                    self.wr(&mut h, &p, v)?;
                }
            }
            Some((w, d)) if self.narrow => {
                // Each pass starts d cells after the last one and writes at w relative
                // to its start, so only cells between the first pass's and the last
                // pass's writes can change; the rest keep their values.
                let (a, es, d) = (self.asort(), self.esort(), *d);
                let pb = self.fresh("P", &es)?;
                let entry = self.pos(&st.ptr);
                self.hyps.push(if d > 0 { self.le(&entry, &pb) } else { self.le(&pb, &entry) });
                if let (Some(lo), Some(hi)) = (w.iter().next(), w.iter().next_back()) {
                    let (first, last) = if d > 0 {
                        (format!("(bvadd {entry} {})", self.e(*lo)), format!("(bvadd {pb} {})", self.e(hi - d)))
                    } else {
                        (format!("(bvadd {pb} {})", self.e(lo - d)), format!("(bvadd {entry} {})", self.e(*hi)))
                    };
                    if let Some(pts) = self.static_mods() {
                        // A few fixed cells: no quantifier needed.
                        let cs = self.csort();
                        let mut t = st.tape.clone();
                        for o in pts {
                            let x = format!("(bvadd {} {})", self.p0, self.e(o));
                            let v = self.fresh("h", &cs)?;
                            let inr = format!("(and {} {})", self.le(&first, &x), self.le(&x, &last));
                            t = format!("(store {t} {x} (ite {inr} {v} (select {} {x})))", st.tape);
                        }
                        h.tape = self.def(t, &a)?;
                    } else {
                        let fresh = self.fresh("H", &a)?;
                        let i = self.qvar();
                        let inm = self.in_mods(&i);
                        let range = format!("(and {} {})", self.le(&first, &i), self.le(&i, &last));
                        h.tape = self.def(format!("(lambda (({i} {es})) (ite (and {inm} {range}) (select {fresh} {i}) (select {} {i})))", st.tape), &a)?;
                    }
                }
                h.ptr = Pt { base: pb, off: 0 };
            }
            _ => {
                self.narrowable |= matches!(shape, Some((w, d)) if *d != 0 && !w.is_empty());
                let a = self.asort();
                let es = self.esort();
                let fresh = self.fresh("H", &a)?;
                let i = self.qvar();
                let inm = self.in_mods(&i);
                h.tape = self.def(format!("(lambda (({i} {es})) (ite {inm} (select {fresh} {i}) (select {} {i})))", st.tape), &a)?;
                let pb = self.fresh("P", &es)?;
                h.ptr = Pt { base: pb, off: 0 };
            }
        }
        Ok(h)
    }

    fn invariant_loop(&mut self, i: usize, j: usize, inv: &Annotation, st: &mut ASt) -> Result<(), Stop> {
        let p = self.s.p;
        let pos = p.ops[i].pos;
        let at = inv.pos;
        let shape = self.shape(i + 1, j);
        let moving = !matches!(shape, Some((_, 0)));
        if moving && inv.decreases.is_none() {
            return Err(unknown(
                format!("the loop at {}:{} moves the pointer, so its invariant needs `decreases e` (a value that goes down on every pass)", pos.line, pos.col),
                at,
            ));
        }
        if let Some((w, 0)) = &shape {
            for o in w {
                let tp = Pt { base: st.ptr.base.clone(), off: st.ptr.off + o };
                self.check_frame(&tp, pos, "the loop changes", st)?;
            }
        }
        let body_marks: Vec<String> = (i + 1..j)
            .filter_map(|k| if let OpKind::Assert(a) = p.ops[k].kind { Some(a) } else { None })
            .flat_map(|a| p.annots[a as usize].marks.iter().map(|(n, _)| n.clone()))
            .collect();
        for c in &inv.conds {
            let g = self.cond(c, st, at, true)?;
            self.vc(&g, format!("the invariant may not hold when the loop at {}:{} is reached: `{}`", pos.line, pos.col, c.text), at, st)?;
        }
        let sh = self.havoc(st, &shape, &body_marks)?;
        let saved = self.hyps.clone();
        for c in &inv.conds {
            let g = self.cond(c, &sh, at, false)?;
            self.hyps.push(g);
        }
        let hp = sh.ptr.clone();
        let ch = self.rd(&sh, &hp, pos, "the loop tests")?;
        let z = bv(0, self.cw);
        self.hyps.push(format!("(distinct {ch} {z})"));
        let es = self.esort();
        let dh = match &inv.decreases {
            Some(e) => {
                let t = self.term(e, &sh, at)?;
                Some(self.def(t, &es)?)
            }
            None => None,
        };
        let mut sb = sh.clone();
        self.exec(i + 2, j, &mut sb)?;
        for c in &inv.conds {
            let g = self.cond(c, &sb, at, true)?;
            self.vc(&g, format!("one pass of the loop at {}:{} may break the invariant `{}`", pos.line, pos.col, c.text), at, &sh)?;
        }
        if !moving {
            if sb.ptr != sh.ptr {
                self.hyps = saved;
                return Err(unknown(format!("the loop at {}:{} may end each pass in a different place", pos.line, pos.col), pos));
            }
        }
        match (&inv.decreases, dh) {
            (Some(e), Some(dh)) => {
                let db = self.term(e, &sb, at)?;
                let zero = self.e(0);
                let g = format!("(and (bvsle {zero} {dh}) (bvslt {db} {dh}))");
                self.vc(&g, format!("`decreases` may not go down on every pass of the loop at {}:{} (or may be negative)", pos.line, pos.col), at, &sh)?;
            }
            _ => {
                let bp = sb.ptr.clone();
                let x = self.pos(&bp);
                let cb = format!("(select {} {x})", sb.tape);
                self.vc(
                    &format!("(bvult {cb} {ch})"),
                    format!("the loop at {}:{} may not finish: its cell does not go down on every pass; add `decreases ...` to the invariant", pos.line, pos.col),
                    at,
                    &sh,
                )?;
            }
        }
        self.hyps = saved;
        let sx = self.havoc(st, &shape, &body_marks)?;
        for c in &inv.conds {
            let g = self.cond(c, &sx, at, false)?;
            self.hyps.push(g);
        }
        let xp = sx.ptr.clone();
        let cx = self.rd(&sx, &xp, pos, "the loop tests")?;
        self.hyps.push(format!("(= {cx} {z})"));
        *st = sx;
        Ok(())
    }

    /// An inner contract in place of its code (see the offset method's `call`).
    fn call(&mut self, ci: usize, st: &mut ASt) -> Result<(), Stop> {
        let s = self.s;
        let p = s.p;
        let c = &p.contracts[ci];
        let req = &p.annots[c.requires as usize];
        let ens = &p.annots[c.ensures as usize];
        let at = req.pos;
        let inner = Setup::new(p, c, &s.cfg)
            .map_err(|(m, _)| unknown(format!("the contract at {}:{} cannot be used as a summary: {m}", at.line, at.col), at))?;
        if inner.abs.is_some() {
            return Err(unknown(format!("the contract at {}:{} starts at a fixed cell (p=N); start it at a mark to use it here", at.line, at.col), at));
        }
        let start = st.ptr.clone();
        self.set_marks(req, st)?;
        for cnd in &req.conds {
            let g = self.cond(cnd, st, at, true)?;
            self.vc(&g, format!("the requires of the contract at {}:{} may fail here: `{}`", at.line, at.col, cnd.text), at, st)?;
            self.hyps.push(g);
        }
        let es = self.esort();
        let mut olds = Vec::new();
        for e in &req.olds {
            let t = self.term(e, st, at)?;
            olds.push(self.def(t, &es)?);
        }
        // Its cells (and spans) in our terms; they must be ones our contract names.
        let what = format!("the contract at {}:{} names", at.line, at.col);
        let cells: Vec<i64> = match &inner.modifies {
            Some(m) => m.iter().copied().collect(),
            None => inner.frame.keys().copied().collect(),
        };
        for o in inner.frame.keys() {
            let tp = Pt { base: start.base.clone(), off: start.off + o };
            self.check_frame(&tp, at, &what, st)?;
        }
        let mut spans = Vec::new();
        for (x, y) in inner.spans.iter().chain(inner.mod_spans.iter()) {
            let (px, py) = (self.pos_of(x, st, at)?, self.pos_of(y, st, at)?);
            spans.push((self.pos(&px), self.pos(&py)));
        }
        let i = self.qvar();
        let a = self.asort();
        let mut parts: Vec<String> = cells.iter().map(|o| format!("(= {i} {})", self.pos(&Pt { base: start.base.clone(), off: start.off + o }))).collect();
        let mspans: Vec<(String, String)> = if inner.modifies.is_some() || !inner.mod_spans.is_empty() {
            let mut v = Vec::new();
            for (x, y) in &inner.mod_spans {
                let (px, py) = (self.pos_of(x, st, at)?, self.pos_of(y, st, at)?);
                v.push((self.pos(&px), self.pos(&py)));
            }
            v
        } else {
            spans.clone()
        };
        for (x, y) in &mspans {
            parts.push(format!("(and (bvsle {x} {i}) (bvsle {i} {y}))"));
        }
        for (x, y) in &spans {
            let inf = self.in_frame(&i);
            let g = format!("(forall (({i} {es})) (=> (and (bvsle {x} {i}) (bvsle {i} {y})) {inf}))");
            self.vc(&g, format!("{what} cells this contract may not name"), at, st)?;
        }
        let changes = if parts.is_empty() { "false".to_string() } else { format!("(or {})", parts.join(" ")) };
        let fresh = self.fresh("S", &a)?;
        st.tape = self.def(format!("(lambda (({i} {es})) (ite {changes} (select {fresh} {i}) (select {} {i})))", st.tape), &a)?;
        let end = ens
            .conds
            .iter()
            .find_map(|c| match (&c.lhs, c.op) {
                (Lhs::Expr(Expr::Ptr), CmpOp::Eq) => Some(c.rhs.clone()),
                _ => None,
            })
            .ok_or_else(|| unknown(format!("the contract at {}:{} does not say where the pointer ends; add p=... to its {{ensures}}", at.line, at.col), ens.pos))?;
        // The pointer: from p=... in the ensures, in this state's marks (with olds).
        self.olds.push(olds);
        let np = self.pos_of(&end, st, ens.pos)?;
        st.ptr = np;
        for k in c.start + 1..c.end {
            if let OpKind::Assert(a) = p.ops[k].kind {
                for (n, _) in &p.annots[a as usize].marks {
                    if !req.marks.iter().any(|(m, _)| m == n) {
                        st.marks.remove(n);
                    }
                }
            }
        }
        self.set_marks(ens, st)?;
        for cnd in &ens.conds {
            let g = self.cond(cnd, st, ens.pos, false)?;
            self.hyps.push(g);
        }
        self.olds.pop();
        if !self.used.contains(&at) {
            self.used.push(at);
        }
        Ok(())
    }
}
