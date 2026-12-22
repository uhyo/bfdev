//! Source parsing: BF commands plus the bfdev extensions
//! (`//` line comments, `#` markers, `{...}` annotations).

use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmd {
    Inc,
    Dec,
    Left,
    Right,
    Out,
    In,
    Open,
    Close,
}

impl Cmd {
    pub fn from_char(c: char) -> Option<Cmd> {
        Some(match c {
            '+' => Cmd::Inc,
            '-' => Cmd::Dec,
            '<' => Cmd::Left,
            '>' => Cmd::Right,
            '.' => Cmd::Out,
            ',' => Cmd::In,
            '[' => Cmd::Open,
            ']' => Cmd::Close,
            _ => return None,
        })
    }
    pub fn ch(self) -> char {
        match self {
            Cmd::Inc => '+',
            Cmd::Dec => '-',
            Cmd::Left => '<',
            Cmd::Right => '>',
            Cmd::Out => '.',
            Cmd::In => ',',
            Cmd::Open => '[',
            Cmd::Close => ']',
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpKind {
    Cmd(Cmd),
    /// `#`: a breakpoint marker written in the source.
    Marker,
    /// `{...}` assertion annotation (index into `Program::annots`).
    Assert(u32),
}

impl OpKind {
    pub fn label(self) -> String {
        match self {
            OpKind::Cmd(c) => c.ch().to_string(),
            OpKind::Marker => "#".into(),
            OpKind::Assert(_) => "{assert}".into(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Op {
    pub kind: OpKind,
    pub pos: Pos,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn apply(self, a: i64, b: i64) -> bool {
        match self {
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,
            CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,
            CmpOp::Ge => a >= b,
        }
    }
}

/// Where a cell address is counted from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Base {
    /// `@5`: absolute cell index
    Abs,
    /// `@+1`, `@-2`: relative to the pointer
    Ptr,
    /// `@F+3`, `@total`: relative to a `{mark F}` or a `{layout}` name
    Name(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Addr {
    pub base: Base,
    pub off: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

/// An integer expression inside an annotation or a `--when` condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Int(i64),
    /// `p`: pointer position
    Ptr,
    /// `c`: current cell
    Cell,
    /// `steps`
    Steps,
    /// `out`: number of output bytes so far
    Out,
    /// `read`: number of input bytes read so far
    Read,
    /// `last`: the last byte read (-1 before the first read, or after reading past the end)
    Last,
    /// `@N`, `@+1`, `@F+3`, `@name`: the value of one cell
    At(Addr),
    /// A bare name: the value of a `{layout}` cell, or else the position of a `{mark}`.
    Name(String),
    Neg(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    /// `(a<b)` inside parentheses: 1 when true, 0 when false
    Cmp(CmpOp, Box<Expr>, Box<Expr>),
    /// `old(e)`: the value `e` had when the enclosing `{requires}` ran (as parsed).
    Old(Box<Expr>),
    /// `old(e)` after linking: index into the contract's saved values.
    OldRef(u32),
    /// The position of an address (a range end such as `F+3` in `@F+3:p-1`).
    Pos(Addr),
    /// `next0(e)`: the position of the first zero cell at or right of position e.
    Next0(Box<Expr>),
    /// `prev0(e)`: the position of the first zero cell at or left of position e.
    Prev0(Box<Expr>),
    /// `@(e)`: the value of the cell at position e.
    AtPos(Box<Expr>),
    /// `if c then a else b` (c counts as true when non-zero). `&&`, `||`, `=>`,
    /// `!`, `min` and `max` are written with it.
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
}

impl Expr {
    /// The value if the expression has no variables.
    pub fn constant(&self) -> Option<i64> {
        match self {
            Expr::Int(v) => Some(*v),
            Expr::Neg(e) => e.constant()?.checked_neg(),
            Expr::Bin(op, a, b) => op.apply(a.constant()?, b.constant()?).ok(),
            Expr::Cmp(op, a, b) => Some(op.apply(a.constant()?, b.constant()?) as i64),
            Expr::Ite(c, a, b) => if c.constant()? != 0 { a.constant() } else { b.constant() },
            _ => None,
        }
    }

    /// Bare names used in the expression.
    pub fn names(&self, out: &mut Vec<String>) {
        match self {
            Expr::Name(n) => out.push(n.clone()),
            Expr::At(Addr { base: Base::Name(n), .. }) => out.push(n.clone()),
            Expr::Neg(e) | Expr::Old(e) | Expr::Next0(e) | Expr::Prev0(e) | Expr::AtPos(e) => e.names(out),
            Expr::Pos(Addr { base: Base::Name(n), .. }) => out.push(n.clone()),
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) => {
                a.names(out);
                b.names(out);
            }
            Expr::Ite(c, a, b) => {
                c.names(out);
                a.names(out);
                b.names(out);
            }
            _ => {}
        }
    }

    /// Visit every sub-expression (pre-order).
    pub fn walk(&self, f: &mut dyn FnMut(&Expr)) {
        f(self);
        match self {
            Expr::Neg(e) | Expr::Old(e) | Expr::Next0(e) | Expr::Prev0(e) | Expr::AtPos(e) => e.walk(f),
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) => {
                a.walk(f);
                b.walk(f);
            }
            Expr::Ite(c, a, b) => {
                c.walk(f);
                a.walk(f);
                b.walk(f);
            }
            _ => {}
        }
    }

    /// Replace `old(e)` by references into `olds`. Returns an error for `old` inside `old`.
    pub fn link_olds(&mut self, olds: &mut Vec<Expr>) -> Result<(), String> {
        match self {
            Expr::Old(e) => {
                let mut inner = false;
                e.walk(&mut |x| inner |= matches!(x, Expr::Old(_)));
                if inner {
                    return Err("`old(...)` cannot contain another `old(...)`".into());
                }
                let k = match olds.iter().position(|o| o == e.as_ref()) {
                    Some(k) => k,
                    None => {
                        olds.push((**e).clone());
                        olds.len() - 1
                    }
                };
                *self = Expr::OldRef(k as u32);
                Ok(())
            }
            Expr::Neg(e) | Expr::Next0(e) | Expr::Prev0(e) | Expr::AtPos(e) => e.link_olds(olds),
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) => {
                a.link_olds(olds)?;
                b.link_olds(olds)
            }
            Expr::Ite(c, a, b) => {
                c.link_olds(olds)?;
                a.link_olds(olds)?;
                b.link_olds(olds)
            }
            _ => Ok(()),
        }
    }

    pub fn has_old(&self) -> bool {
        let mut found = false;
        self.walk(&mut |x| found |= matches!(x, Expr::Old(_) | Expr::OldRef(_)));
        found
    }

    /// `NAME`, `NAME+k`, `k+NAME`, `NAME-k` (k constant) -> (NAME, k).
    pub fn name_plus_const(&self) -> Option<(&str, i64)> {
        match self {
            Expr::Name(n) => Some((n, 0)),
            Expr::Bin(BinOp::Add, a, b) => match (a.as_ref(), b.constant()) {
                (Expr::Name(n), Some(k)) => Some((n, k)),
                _ => match (a.constant(), b.as_ref()) {
                    (Some(k), Expr::Name(n)) => Some((n, k)),
                    _ => None,
                },
            },
            Expr::Bin(BinOp::Sub, a, b) => match (a.as_ref(), b.constant()) {
                (Expr::Name(n), Some(k)) => Some((n, -k)),
                _ => None,
            },
            _ => None,
        }
    }
}

impl BinOp {
    pub fn apply(self, a: i64, b: i64) -> Result<i64, String> {
        let r = match self {
            BinOp::Add => a.checked_add(b),
            BinOp::Sub => a.checked_sub(b),
            BinOp::Mul => a.checked_mul(b),
            BinOp::Div => {
                if b == 0 {
                    return Err("division by zero".into());
                }
                a.checked_div_euclid(b)
            }
            BinOp::Mod => {
                if b == 0 {
                    return Err("modulo by zero".into());
                }
                a.checked_rem_euclid(b)
            }
        };
        r.ok_or_else(|| "arithmetic overflow".into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lhs {
    /// `@N:M`, `@+1:+8`, `@F+1:F+8`: every cell in the range
    Range(Addr, Addr),
    /// `@F:p-1`, `@F:next0(F)-1`: every cell between two positions given as expressions
    /// (an empty range when the end is before the start)
    Span(Expr, Expr),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Cond {
    pub lhs: Lhs,
    pub op: CmpOp,
    pub rhs: Expr,
    pub text: String,
}

/// What an annotation is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnnKind {
    /// `{p=3 c=0}`: checked when reached.
    Assert,
    /// `{requires ...}`: starts a contract; checked on entry, saves `old(...)` values.
    Requires,
    /// `{ensures ...}`: ends the contract opened by the nearest `{requires}`.
    Ensures,
    /// `{invariant ...}`: right after `[`; holds each time the loop condition is tested.
    Invariant,
}

#[derive(Clone, Debug)]
pub struct Annotation {
    #[allow(dead_code)]
    pub pos: Pos,
    pub text: String,
    pub conds: Vec<Cond>,
    /// `{mark F}` or `{mark F=p-3}`: record a position under this name.
    pub marks: Vec<(String, Option<Expr>)>,
    pub kind: AnnKind,
    /// `modifies a b @F+3:F+5` (requires/ensures): the cells the contract may change.
    /// `None` when the contract does not say, and then nothing is checked.
    pub modifies: Option<Vec<(Addr, Addr)>>,
    /// `modifies @F:next0(F)`: ranges whose ends are expressions.
    pub modifies_spans: Vec<(Expr, Expr)>,
    /// `reads @F:next0(F)` (requires): cells the code may read but not change.
    pub reads: Vec<(Addr, Addr)>,
    pub reads_spans: Vec<(Expr, Expr)>,
    /// `decreases e` (invariant): a value that goes down on every pass.
    pub decreases: Option<Expr>,
    /// Requires: the expressions of `old(...)` used before the matching ensures.
    pub olds: Vec<Expr>,
    /// Requires: the cells the contract names; those `modifies` does not cover must not
    /// change (checked at ensures).
    pub keep: Vec<(Addr, Addr)>,
    /// Requires: named ranges whose ends are expressions (evaluated when it runs).
    pub keep_spans: Vec<(Expr, Expr)>,
    /// Requires/ensures: index of the matching annotation (NONE if unmatched).
    pub pair: u32,
}

impl Annotation {
    pub fn plain(pos: Pos, text: String, conds: Vec<Cond>, marks: Vec<(String, Option<Expr>)>) -> Annotation {
        Annotation { pos, text, conds, marks, kind: AnnKind::Assert, modifies: None,
            modifies_spans: Vec::new(),
            reads: Vec::new(),
            reads_spans: Vec::new(),
            decreases: None,
            olds: Vec::new(),
            keep: Vec::new(),
            keep_spans: Vec::new(),
            pair: NONE,
        }
    }
}

/// A `{requires}` ... `{ensures}` pair.
#[derive(Clone, Debug)]
pub struct Contract {
    /// Op indexes of the two annotations.
    pub start: usize,
    pub end: usize,
    /// Annotation indexes.
    pub requires: u32,
    pub ensures: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Error,
    Warning,
    Info,
}

#[derive(Clone, Debug, Serialize)]
pub struct Diag {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub line: u32,
    pub col: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub related: Option<Pos>,
}

impl Diag {
    pub fn new(severity: Severity, code: &'static str, pos: Pos, message: impl Into<String>) -> Diag {
        Diag { severity, code, message: message.into(), line: pos.line, col: pos.col, related: None }
    }
    pub fn related(mut self, p: Pos) -> Diag {
        self.related = Some(p);
        self
    }
}

pub struct Program {
    pub name: String,
    pub lines: Vec<String>,
    pub ops: Vec<Op>,
    /// For `[`/`]` ops: index of the matching bracket. Unused for others.
    pub jump: Vec<u32>,
    /// Innermost enclosing `[` for each op (a `]` belongs to its own loop). u32::MAX = top level.
    pub parent: Vec<u32>,
    pub annots: Vec<Annotation>,
    /// `{requires}`/`{ensures}` pairs, in source order of their `{requires}`.
    pub contracts: Vec<Contract>,
    pub pragmas: Vec<(String, String, Pos)>,
    /// `{layout ...}` names: name -> address. A name that two layouts define is
    /// listed once per layout, qualified as `MARK.name`.
    pub layout: Vec<(String, Addr)>,
    /// Every layout field as written: name -> address.
    pub fields: Vec<(String, Addr)>,
    /// Per op: inside a `{nowrap}` region, where `+` and `-` must not wrap.
    /// Empty when the program has no such region.
    pub checked: Vec<bool>,
    pub line_comment: Vec<String>,
    pub line_prose: Vec<String>,
    pub line_has_ops: Vec<bool>,
    pub diags: Vec<Diag>,
}

pub const NONE: u32 = u32::MAX;

pub struct AssertParts {
    pub kind: AnnKind,
    pub conds: Vec<Cond>,
    pub marks: Vec<(String, Option<Expr>)>,
    pub modifies: Option<Vec<(Addr, Addr)>>,
    pub modifies_spans: Vec<(Expr, Expr)>,
    pub reads: Vec<(Addr, Addr)>,
    pub reads_spans: Vec<(Expr, Expr)>,
    pub decreases: Option<Expr>,
}

pub enum Annotated {
    Assert(AssertParts),
    Config(Vec<(String, String)>),
    Layout(Vec<(String, Addr)>),
    /// `{nowrap}` (true) or `{wrap}` (false).
    NoWrap(bool),
}

fn tokenize(s: &str) -> Vec<String> {
    // Split on whitespace and commas, but keep 'x' character literals and
    // parenthesised parts intact, and join pieces around operators so that
    // `a + b <= 1` is one condition.
    let mut out: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut in_quote = false;
    let mut escaped = false;
    let mut depth = 0i32;
    for c in s.chars() {
        if in_quote {
            cur.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '\'' {
                in_quote = false;
            }
            continue;
        }
        match c {
            '\'' => {
                in_quote = true;
                cur.push(c);
            }
            '(' => {
                depth += 1;
                cur.push(c);
            }
            ')' => {
                depth -= 1;
                cur.push(c);
            }
            c if (c.is_whitespace() || c == ',') && depth <= 0 => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            c if c.is_whitespace() => {}
            _ => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    const OPS: &str = "+-*/%=<>!&|";
    let mut merged: Vec<String> = Vec::new();
    for t in out {
        let has_cmp = |x: &str| x.contains(['=', '<', '>']);
        let join = merged.last().is_some_and(|prev: &String| {
            let prev_ends_op = prev.ends_with(|c| OPS.contains(c));
            // `!(...)` on its own starts a new condition; `!=` continues one.
            let starts_not = t.starts_with('!') && !t.starts_with("!=");
            let starts_op = t.starts_with(|c| OPS.contains(c)) && !starts_not;
            let starts_sign = t.starts_with(['+', '-']);
            prev_ends_op || (starts_op && !(starts_sign && has_cmp(&t) && has_cmp(prev)))
        });
        if join {
            merged.last_mut().unwrap().push_str(&t);
        } else {
            merged.push(t);
        }
    }
    merged
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic() || c == '_') && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub const RESERVED: [&str; 25] = [
    "p", "ptr", "c", "cell", "steps", "out", "read", "last", "mark", "assert", "config", "layout", "nowrap", "wrap", "requires",
    "ensures", "invariant", "modifies", "decreases", "old", "next0", "prev0", "reads", "min", "max",
];

/// One end of a range: a plain address (`F+3`, `-1`, `7`) or a position expression (`p-1`, `next0(F)`).
fn parse_end(t: &str) -> Result<Result<Addr, Expr>, String> {
    if let Ok(a) = parse_addr(t) {
        let reserved = matches!(&a.base, Base::Name(n) if RESERVED.contains(&n.as_str()));
        if !reserved {
            return Ok(Ok(a));
        }
    }
    parse_expr(t).map(Err)
}

/// Split `@a:b` at its top-level `:`.
fn split_range(b: &str) -> Option<(&str, &str)> {
    let mut depth = 0;
    for (i, c) in b.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ':' if depth == 0 => return Some((&b[..i], &b[i + 1..])),
            _ => {}
        }
    }
    None
}

/// `@a:b` as a plain range, or as a span when an end is an expression.
fn parse_range(b: &str) -> Result<Lhs, String> {
    let (a, c) = split_range(b).ok_or("not a range")?;
    match (parse_end(a)?, parse_end(c)?) {
        (Ok(x), Ok(y)) => {
            if x.base == y.base && x.off > y.off {
                return Err("range start is after range end".into());
            }
            Ok(Lhs::Range(x, y))
        }
        (x, y) => {
            let e = |v: Result<Addr, Expr>| match v {
                Ok(a) => Expr::Pos(a),
                Err(x) => x,
            };
            Ok(Lhs::Span(e(x), e(y)))
        }
    }
}

/// `name`, `@addr` or `@a:b` in a `modifies` list.
fn parse_cells(tok: &str) -> Result<Lhs, String> {
    if let Some(b) = tok.strip_prefix('@') {
        if split_range(b).is_some() {
            return parse_range(b).map_err(|e| format!("`{tok}`: {e}"));
        }
        let a = parse_addr(b)?;
        return Ok(Lhs::Range(a.clone(), a));
    }
    if is_ident(tok) || tok.split_once('.').is_some_and(|(a, b)| is_ident(a) && is_ident(b)) {
        let a = Addr { base: Base::Name(tok.to_string()), off: 0 };
        return Ok(Lhs::Range(a.clone(), a));
    }
    Err(format!("`{tok}` in `modifies` is not a cell: use a layout name, @F+3 or a range @F+3:F+5"))
}

pub fn parse_annotation(text: &str) -> Result<Annotated, String> {
    let toks = tokenize(text);
    if toks.is_empty() {
        return Err("empty annotation".into());
    }
    if toks[0] == "config" {
        let mut pairs = Vec::new();
        for tok in &toks[1..] {
            let (k, v) = tok
                .split_once('=')
                .ok_or_else(|| format!("config item `{tok}` must be key=value"))?;
            pairs.push((k.to_string(), v.to_string()));
        }
        return Ok(Annotated::Config(pairs));
    }
    if toks.len() == 1 && (toks[0] == "nowrap" || toks[0] == "wrap") {
        return Ok(Annotated::NoWrap(toks[0] == "nowrap"));
    }
    if toks[0] == "layout" {
        let mut rest = &toks[1..];
        let base = match rest.first() {
            Some(t) if t.ends_with(':') => {
                let n = &t[..t.len() - 1];
                if !is_ident(n) {
                    return Err(format!("`{t}`: expected a mark name followed by `:`"));
                }
                rest = &rest[1..];
                Base::Name(n.to_string())
            }
            _ => Base::Abs,
        };
        let mut out = Vec::new();
        for tok in rest {
            let (n, v) = tok.split_once('=').ok_or_else(|| format!("layout item `{tok}` must be name=offset"))?;
            if !is_ident(n) || RESERVED.contains(&n) {
                return Err(format!("`{n}` cannot be used as a cell name"));
            }
            let off = v.trim_start_matches('+').parse::<i64>().map_err(|_| format!("`{v}` is not an offset"))?;
            out.push((n.to_string(), Addr { base: base.clone(), off }));
        }
        if out.is_empty() {
            return Err("empty layout".into());
        }
        return Ok(Annotated::Layout(out));
    }
    let mut conds = Vec::new();
    let mut marks = Vec::new();
    let mut modifies: Option<Vec<(Addr, Addr)>> = None;
    let mut modifies_spans: Vec<(Expr, Expr)> = Vec::new();
    let mut reads: Vec<(Addr, Addr)> = Vec::new();
    let mut reads_spans: Vec<(Expr, Expr)> = Vec::new();
    let mut decreases = None;
    let kind = match toks[0].as_str() {
        "requires" => AnnKind::Requires,
        "ensures" => AnnKind::Ensures,
        "invariant" => AnnKind::Invariant,
        _ => AnnKind::Assert,
    };
    let mut i = if toks[0] == "assert" || kind != AnnKind::Assert { 1 } else { 0 };
    while i < toks.len() {
        if toks[i] == "reads" {
            if kind != AnnKind::Requires {
                return Err("`reads` belongs in a {requires ...}".into());
            }
            i += 1;
            while i < toks.len() && !toks[i].contains(['=', '<', '>']) && !["mark", "modifies", "reads", "decreases"].contains(&toks[i].as_str()) {
                match parse_cells(&toks[i])? {
                    Lhs::Range(a, b) => reads.push((a, b)),
                    Lhs::Span(a, b) => reads_spans.push((a, b)),
                    Lhs::Expr(_) => unreachable!(),
                }
                i += 1;
            }
            continue;
        }
        if toks[i] == "modifies" {
            if !matches!(kind, AnnKind::Requires | AnnKind::Ensures) {
                return Err("`modifies` belongs in a {requires ...} or {ensures ...}".into());
            }
            let list = modifies.get_or_insert_with(Vec::new);
            i += 1;
            while i < toks.len() && !toks[i].contains(['=', '<', '>']) && !["mark", "modifies", "reads", "decreases"].contains(&toks[i].as_str()) {
                match parse_cells(&toks[i])? {
                    Lhs::Range(a, b) => list.push((a, b)),
                    Lhs::Span(a, b) => modifies_spans.push((a, b)),
                    Lhs::Expr(_) => unreachable!(),
                }
                i += 1;
            }
            continue;
        }
        if toks[i] == "decreases" {
            if kind != AnnKind::Invariant {
                return Err("`decreases` belongs in an {invariant ...}".into());
            }
            let t = toks.get(i + 1).ok_or("`decreases` needs a value, e.g. decreases n")?;
            decreases = Some(parse_expr(t).map_err(|e| format!("`decreases {t}`: {e}"))?);
            i += 2;
            continue;
        }
        if toks[i] == "mark" {
            let t = toks.get(i + 1).ok_or("`mark` needs a name, e.g. {mark F} or {mark F=p-3}")?;
            let (n, e) = match t.split_once('=') {
                Some((n, e)) => (n, Some(parse_expr(e).map_err(|err| format!("`mark {t}`: {err}"))?)),
                None => (t.as_str(), None),
            };
            if !is_ident(n) || RESERVED.contains(&n) {
                return Err(format!("`{n}` cannot be used as a mark name"));
            }
            marks.push((n.to_string(), e));
            i += 2;
            continue;
        }
        conds.push(parse_cond(&toks[i])?);
        i += 1;
    }
    if conds.is_empty() && marks.is_empty() && kind == AnnKind::Assert {
        return Err("empty assertion".into());
    }
    if kind == AnnKind::Invariant && !marks.is_empty() {
        return Err("an {invariant} cannot set marks; put {mark ...} before the loop".into());
    }
    Ok(Annotated::Assert(AssertParts { kind, conds, marks, modifies, modifies_spans, reads, reads_spans, decreases }))
}

/// Whether a condition uses `&&`, `||`, `=>` or a leading `!` outside parentheses.
fn has_logic(s: &str) -> bool {
    let b = s.as_bytes();
    if b.first() == Some(&b'!') && b.get(1) != Some(&b'=') {
        return true;
    }
    let (mut depth, mut quote) = (0i32, false);
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if quote {
            if c == b'\\' {
                i += 1;
            } else if c == b'\'' {
                quote = false;
            }
        } else {
            match c {
                b'\'' => quote = true,
                b'(' => depth += 1,
                b')' => depth -= 1,
                b'&' | b'|' if depth == 0 && b.get(i + 1) == Some(&c) => return true,
                b'=' if depth == 0 && b.get(i + 1) == Some(&b'>') => return true,
                _ => {}
            }
        }
        i += 1;
    }
    false
}

/// Find the comparison operator outside parentheses and quotes.
fn find_cmp(s: &str) -> Result<(usize, usize, CmpOp), String> {
    let b = s.as_bytes();
    let (mut depth, mut quote) = (0i32, false);
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if quote {
            if c == b'\\' {
                i += 1;
            } else if c == b'\'' {
                quote = false;
            }
        } else {
            match c {
                b'\'' => quote = true,
                b'(' => depth += 1,
                b')' => depth -= 1,
                b'=' | b'!' | b'<' | b'>' if depth == 0 => {
                    let two = b.get(i + 1) == Some(&b'=');
                    let op = match (c, two) {
                        (b'=', true) => CmpOp::Eq,
                        (b'=', false) => CmpOp::Eq,
                        (b'!', true) => CmpOp::Ne,
                        (b'<', true) => CmpOp::Le,
                        (b'<', false) => CmpOp::Lt,
                        (b'>', true) => CmpOp::Ge,
                        (b'>', false) => CmpOp::Gt,
                        _ => return Err(format!("`{s}`: `!` must be followed by `=`")),
                    };
                    return Ok((i, if two { 2 } else { 1 }, op));
                }
                _ => {}
            }
        }
        i += 1;
    }
    Err(format!("`{s}`: expected a comparison such as p=3, c!=0, a+b<=1 or p=F+2"))
}

pub fn parse_cond(s: &str) -> Result<Cond, String> {
    let s = s.trim();
    // `a && b`, `a || b`, `a => b`, `!(a)` or a whole formula in parentheses: one
    // condition that holds when the formula is true.
    let formula = |s: &str| -> Result<Cond, String> {
        let chars: Vec<char> = s.chars().filter(|c| !c.is_whitespace()).collect();
        let mut p = ExprParser { c: chars, i: 0 };
        let e = p.imp().map_err(|e| format!("`{s}`: {e}"))?;
        if p.i < p.c.len() {
            let rest: String = p.c[p.i..].iter().collect();
            return Err(format!("`{s}`: unexpected `{rest}`"));
        }
        Ok(Cond { lhs: Lhs::Expr(e), op: CmpOp::Ne, rhs: Expr::Int(0), text: s.to_string() })
    };
    if has_logic(s) {
        return formula(s);
    }
    let (k, len, op) = match find_cmp(s) {
        Ok(x) => x,
        Err(e) => {
            // `(a || b)`: a formula whose comparisons are all inside parentheses.
            if s.starts_with('(') {
                if let Ok(c) = formula(s) {
                    if let Lhs::Expr(Expr::Cmp(..) | Expr::Ite(..)) = c.lhs {
                        return Ok(c);
                    }
                }
            }
            return Err(e);
        }
    };
    let (l, r) = (s[..k].trim(), s[k + len..].trim());
    if r.starts_with(['=', '<', '>', '!']) {
        return Err(format!("`{s}`: bad operator"));
    }
    let lhs = match l.strip_prefix('@') {
        Some(b) if split_range(b).is_some() => parse_range(b).map_err(|e| format!("`{s}`: {e}"))?,
        _ => Lhs::Expr(parse_expr(l).map_err(|e| format!("`{s}`: {e}"))?),
    };
    let rhs = parse_expr(r).map_err(|e| format!("`{s}`: {e}"))?;
    Ok(Cond { lhs, op, rhs, text: s.to_string() })
}

pub fn parse_expr(s: &str) -> Result<Expr, String> {
    let chars: Vec<char> = s.chars().filter(|c| !c.is_whitespace()).collect();
    if chars.is_empty() {
        return Err("missing value".into());
    }
    let mut p = ExprParser { c: chars, i: 0 };
    let e = p.sum()?;
    if p.i < p.c.len() {
        let rest: String = p.c[p.i..].iter().collect();
        return Err(format!("unexpected `{rest}`"));
    }
    Ok(e)
}

/// 1 when `e` is non-zero, else 0 (a comparison or a logic formula already is).
fn truth(e: Expr) -> Expr {
    fn is01(e: &Expr) -> bool {
        match e {
            Expr::Cmp(..) | Expr::Int(0 | 1) => true,
            Expr::Ite(_, a, b) => is01(a) && is01(b),
            _ => false,
        }
    }
    if is01(&e) { e } else { Expr::Cmp(CmpOp::Ne, Box::new(e), Box::new(Expr::Int(0))) }
}

struct ExprParser {
    c: Vec<char>,
    i: usize,
}

impl ExprParser {
    fn peek(&self) -> Option<char> {
        self.c.get(self.i).copied()
    }

    /// `a => b` (right-associative), lowest precedence. Logic values are 1 or 0.
    fn imp(&mut self) -> Result<Expr, String> {
        let a = self.or()?;
        if self.peek() == Some('=') && self.c.get(self.i + 1) == Some(&'>') {
            self.i += 2;
            let b = self.imp()?;
            return Ok(Expr::Ite(Box::new(a), Box::new(truth(b)), Box::new(Expr::Int(1))));
        }
        Ok(a)
    }

    fn or(&mut self) -> Result<Expr, String> {
        let mut e = self.and()?;
        while self.peek() == Some('|') && self.c.get(self.i + 1) == Some(&'|') {
            self.i += 2;
            let b = self.and()?;
            e = Expr::Ite(Box::new(e), Box::new(Expr::Int(1)), Box::new(truth(b)));
        }
        Ok(e)
    }

    fn and(&mut self) -> Result<Expr, String> {
        let mut e = self.cmp()?;
        while self.peek() == Some('&') && self.c.get(self.i + 1) == Some(&'&') {
            self.i += 2;
            let b = self.cmp()?;
            e = Expr::Ite(Box::new(e), Box::new(truth(b)), Box::new(Expr::Int(0)));
        }
        Ok(e)
    }

    /// A sum, optionally compared with another: `(a<b)` is 1 or 0.
    fn cmp(&mut self) -> Result<Expr, String> {
        let a = self.sum()?;
        let two = |p: &Self, c: char| p.c.get(p.i + 1) == Some(&c);
        let op = match self.peek() {
            Some('=') if two(self, '>') => return Ok(a),
            Some('=') => {
                self.i += if two(self, '=') { 2 } else { 1 };
                CmpOp::Eq
            }
            Some('!') if two(self, '=') => {
                self.i += 2;
                CmpOp::Ne
            }
            Some('<') if two(self, '=') => {
                self.i += 2;
                CmpOp::Le
            }
            Some('>') if two(self, '=') => {
                self.i += 2;
                CmpOp::Ge
            }
            Some('<') => {
                self.i += 1;
                CmpOp::Lt
            }
            Some('>') => {
                self.i += 1;
                CmpOp::Gt
            }
            _ => return Ok(a),
        };
        let b = self.sum()?;
        Ok(Expr::Cmp(op, Box::new(a), Box::new(b)))
    }

    fn sum(&mut self) -> Result<Expr, String> {
        let mut e = self.product()?;
        while let Some(op @ ('+' | '-')) = self.peek() {
            self.i += 1;
            let r = self.product()?;
            e = Expr::Bin(if op == '+' { BinOp::Add } else { BinOp::Sub }, Box::new(e), Box::new(r));
        }
        Ok(e)
    }

    fn product(&mut self) -> Result<Expr, String> {
        let mut e = self.unary()?;
        while let Some(op @ ('*' | '/' | '%')) = self.peek() {
            self.i += 1;
            let r = self.unary()?;
            let op = match op {
                '*' => BinOp::Mul,
                '/' => BinOp::Div,
                _ => BinOp::Mod,
            };
            e = Expr::Bin(op, Box::new(e), Box::new(r));
        }
        Ok(e)
    }

    fn unary(&mut self) -> Result<Expr, String> {
        if self.peek() == Some('!') && self.c.get(self.i + 1) != Some(&'=') {
            self.i += 1;
            return Ok(Expr::Cmp(CmpOp::Eq, Box::new(self.unary()?), Box::new(Expr::Int(0))));
        }
        if self.peek() == Some('-') {
            self.i += 1;
            return Ok(Expr::Neg(Box::new(self.unary()?)));
        }
        if self.peek() == Some('+') {
            self.i += 1;
        }
        self.atom()
    }

    fn word(&mut self) -> String {
        let start = self.i;
        loop {
            while self.peek().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
                self.i += 1;
            }
            // `K.m`: a layout field counted from mark K.
            let dot = self.i > start
                && self.c[start].is_ascii_alphabetic()
                && self.peek() == Some('.')
                && self.c.get(self.i + 1).is_some_and(|c| c.is_ascii_alphabetic() || *c == '_');
            if !dot {
                break;
            }
            self.i += 1;
        }
        self.c[start..self.i].iter().collect()
    }

    fn number(&mut self) -> Result<i64, String> {
        let w = self.word();
        let v = if let Some(h) = w.strip_prefix("0x") { i64::from_str_radix(h, 16).ok() } else { w.parse::<i64>().ok() };
        v.ok_or_else(|| format!("`{w}` is not a number"))
    }

    fn atom(&mut self) -> Result<Expr, String> {
        match self.peek() {
            None => Err("missing value".into()),
            Some('(') => {
                self.i += 1;
                let e = self.imp()?;
                if self.peek() != Some(')') {
                    return Err("missing `)`".into());
                }
                self.i += 1;
                Ok(e)
            }
            Some('\'') => {
                let start = self.i;
                self.i += 1;
                while self.peek().is_some_and(|c| c != '\'') {
                    if self.peek() == Some('\\') {
                        self.i += 1;
                    }
                    self.i += 1;
                }
                if self.peek() != Some('\'') {
                    return Err("unterminated character literal".into());
                }
                self.i += 1;
                let lit: String = self.c[start..self.i].iter().collect();
                char_literal(&lit).map(Expr::Int)
            }
            Some('@') if self.c.get(self.i + 1) == Some(&'(') => {
                // @(e): the cell at a computed position.
                self.i += 2;
                let e = self.cmp()?;
                if self.peek() != Some(')') {
                    return Err("missing `)` after @(...".into());
                }
                self.i += 1;
                Ok(Expr::AtPos(Box::new(e)))
            }
            Some('@') => {
                self.i += 1;
                // @+3, @-2, @5, @F, @F+3, @F-1
                let start = self.i;
                if self.peek().is_some_and(|c| c == '+' || c == '-') {
                    self.i += 1;
                }
                let first = self.word();
                if first.is_empty() {
                    return Err("`@` must be followed by a cell address".into());
                }
                if !first.starts_with(|c: char| c.is_ascii_digit()) && matches!(self.peek(), Some('+' | '-')) {
                    // offset of a named address: only when followed by digits
                    let save = self.i;
                    self.i += 1;
                    let n = self.word();
                    if n.is_empty() || !n.chars().all(|c| c.is_ascii_digit()) {
                        self.i = save;
                    }
                }
                let text: String = self.c[start..self.i].iter().collect();
                parse_addr(&text).map(Expr::At)
            }
            Some(c) if c.is_ascii_digit() => self.number().map(Expr::Int),
            Some(c) if c.is_ascii_alphabetic() || c == '_' => {
                let w = self.word();
                if (w == "min" || w == "max") && self.peek() == Some('(') {
                    self.i += 1;
                    let a = self.imp()?;
                    if self.peek() != Some(',') {
                        return Err(format!("{w}(a,b) takes two values"));
                    }
                    self.i += 1;
                    let b = self.imp()?;
                    if self.peek() != Some(')') {
                        return Err(format!("missing `)` after {w}(..."));
                    }
                    self.i += 1;
                    let op = if w == "min" { CmpOp::Le } else { CmpOp::Ge };
                    let c = Expr::Cmp(op, Box::new(a.clone()), Box::new(b.clone()));
                    return Ok(Expr::Ite(Box::new(c), Box::new(a), Box::new(b)));
                }
                if (w == "next0" || w == "prev0") && self.peek() == Some('(') {
                    self.i += 1;
                    let e = self.cmp()?;
                    if self.peek() != Some(')') {
                        return Err(format!("missing `)` after {w}(..."));
                    }
                    self.i += 1;
                    return Ok(if w == "next0" { Expr::Next0(Box::new(e)) } else { Expr::Prev0(Box::new(e)) });
                }
                if w == "old" && self.peek() == Some('(') {
                    self.i += 1;
                    let e = self.cmp()?;
                    if self.peek() != Some(')') {
                        return Err("missing `)` after old(...".into());
                    }
                    self.i += 1;
                    return Ok(Expr::Old(Box::new(e)));
                }
                Ok(match w.as_str() {
                    "p" | "ptr" => Expr::Ptr,
                    "c" | "cell" => Expr::Cell,
                    "steps" => Expr::Steps,
                    "out" => Expr::Out,
                    "read" => Expr::Read,
                    "last" => Expr::Last,
                    _ => Expr::Name(w),
                })
            }
            Some(c) => Err(format!("unexpected `{c}`")),
        }
    }
}

fn char_literal(v: &str) -> Result<i64, String> {
    let chars: Vec<char> = v.chars().collect();
    let inner: String = chars[1..chars.len() - 1].iter().collect();
    let c = match inner.as_str() {
        "\\n" => '\n',
        "\\t" => '\t',
        "\\r" => '\r',
        "\\0" => '\0',
        "\\\\" => '\\',
        "\\'" => '\'',
        s if s.chars().count() == 1 => s.chars().next().unwrap(),
        _ => return Err(format!("bad character literal {v}")),
    };
    Ok(c as i64)
}

fn parse_i64(s: &str) -> Result<i64, String> {
    s.trim().trim_start_matches('+').parse::<i64>().map_err(|_| format!("`{s}` is not an integer"))
}

/// `NAME`, `NAME+3`, `NAME-1` -> (NAME, offset)
/// Where a layout name points. `K.m` is field `m` counted from mark `K`: from K's own
/// layout if it has an `m`, else with the offset `m` has in the layout that defines it.
/// Ok(None): not a layout name (so a mark, if anything).
pub fn lookup_name(n: &str, fields: &[(String, Addr)]) -> Result<Option<Addr>, String> {
    match n.split_once('.') {
        Some((k, f)) => {
            if let Some((_, a)) = fields.iter().find(|(m, a)| m == f && a.base == Base::Name(k.to_string())) {
                return Ok(Some(a.clone()));
            }
            let rel: Vec<i64> = fields.iter().filter(|(m, a)| m == f && a.base != Base::Abs).map(|(_, a)| a.off).collect();
            match rel.as_slice() {
                [] if fields.iter().any(|(m, _)| m == f) => {
                    Err(format!("`{n}`: `{f}` is a fixed cell; `MARK.{f}` needs a field of a {{layout MARK: ...}}"))
                }
                [] => Err(format!("`{n}`: no {{layout}} defines a field `{f}`")),
                [o, rest @ ..] if rest.iter().all(|x| x == o) => Ok(Some(Addr { base: Base::Name(k.to_string()), off: *o })),
                _ => Err(format!("`{n}`: layouts give `{f}` different offsets; name the layout's own mark, e.g. `F.{f}`")),
            }
        }
        None => {
            let defs: Vec<&Addr> = fields.iter().filter(|(m, _)| m == n).map(|(_, a)| a).collect();
            match defs.as_slice() {
                [] => Ok(None),
                [a] => Ok(Some((*a).clone())),
                many => Err(format!(
                    "`{n}` is a field of several layouts ({}); write which one, e.g. `{}`",
                    many.iter()
                        .filter_map(|a| if let Base::Name(b) = &a.base { Some(format!("{b}.{n}")) } else { None })
                        .collect::<Vec<_>>()
                        .join(", "),
                    many.iter().find_map(|a| if let Base::Name(b) = &a.base { Some(format!("{b}.{n}")) } else { None }).unwrap_or_default()
                )),
            }
        }
    }
}

/// Replace qualified names (`K.m`) by addresses, and report ambiguous plain names.
pub fn qualify_expr(e: &mut Expr, fields: &[(String, Addr)]) -> Result<(), String> {
    match e {
        Expr::Name(n) => {
            let a = lookup_name(n, fields)?;
            if n.contains('.') {
                *e = Expr::At(a.expect("qualified names resolve or fail"));
            }
            Ok(())
        }
        Expr::At(a) => qualify_addr(a, fields),
        Expr::Neg(x) | Expr::Old(x) | Expr::Next0(x) | Expr::Prev0(x) | Expr::AtPos(x) => qualify_expr(x, fields),
        Expr::Pos(a) => qualify_addr(a, fields),
        Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) => {
            qualify_expr(a, fields)?;
            qualify_expr(b, fields)
        }
        Expr::Ite(c, a, b) => {
            qualify_expr(c, fields)?;
            qualify_expr(a, fields)?;
            qualify_expr(b, fields)
        }
        _ => Ok(()),
    }
}

pub fn qualify_addr(a: &mut Addr, fields: &[(String, Addr)]) -> Result<(), String> {
    if let Base::Name(n) = &a.base {
        let found = lookup_name(n, fields)?;
        if n.contains('.') {
            let t = found.expect("qualified names resolve or fail");
            *a = Addr { base: t.base, off: t.off + a.off };
        }
    }
    Ok(())
}

impl Program {
    /// Whether op `i` is inside a `{nowrap}` region.
    #[inline]
    pub fn is_checked(&self, i: usize) -> bool {
        self.checked.get(i).copied().unwrap_or(false)
    }

    /// Resolve qualified names in a condition given on the command line.
    pub fn qualify_cond(&self, c: &mut Cond) -> Result<(), String> {
        match &mut c.lhs {
            Lhs::Expr(e) => qualify_expr(e, &self.fields)?,
            Lhs::Range(a, b) => {
                qualify_addr(a, &self.fields)?;
                qualify_addr(b, &self.fields)?;
            }
            Lhs::Span(a, b) => {
                qualify_expr(a, &self.fields)?;
                qualify_expr(b, &self.fields)?;
            }
        }
        qualify_expr(&mut c.rhs, &self.fields)
    }
}

fn split_name(s: &str) -> Option<(String, i64)> {
    let k = s.find(['+', '-']).unwrap_or(s.len());
    let (n, o) = s.split_at(k);
    if !is_ident(n) && !n.split_once('.').is_some_and(|(a, b)| is_ident(a) && is_ident(b)) {
        return None;
    }
    let off = if o.is_empty() { 0 } else { o.parse::<i64>().ok()? };
    Some((n.to_string(), off))
}

pub fn parse_addr(a: &str) -> Result<Addr, String> {
    let a = a.trim();
    if a.starts_with('+') || a.starts_with('-') {
        return Ok(Addr { base: Base::Ptr, off: parse_i64(a)? });
    }
    if let Ok(n) = a.parse::<i64>() {
        return Ok(Addr { base: Base::Abs, off: n });
    }
    match split_name(a) {
        Some((n, off)) => Ok(Addr { base: Base::Name(n), off }),
        None => Err(format!("`@{a}` is not a cell address (use @5, @+1, @-2, @F+3 or @name)")),
    }
}

impl Program {
    pub fn parse(name: &str, src: &str) -> Program {
        let lines: Vec<String> = src.split('\n').map(|l| l.trim_end_matches('\r').to_string()).collect();
        let n = lines.len();
        let chars: Vec<char> = src.chars().collect();
        let mut ops: Vec<Op> = Vec::new();
        let mut annots = Vec::new();
        let mut pragmas = Vec::new();
        let mut layout: Vec<(String, Addr)> = Vec::new();
        let mut diags = Vec::new();
        let mut line_comment = vec![String::new(); n];
        let mut line_prose = vec![String::new(); n];
        let mut stack: Vec<usize> = Vec::new();
        // `{nowrap}` lasts until `{wrap}` or the end of the loop body it is in.
        let mut nowrap: Vec<bool> = vec![false];
        let mut any_nowrap = false;
        let mut checked: Vec<bool> = Vec::new();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        let (mut line, mut col) = (1u32, 1u32);
        let mut prev: char = '\n';
        let mut i = 0;
        while i < chars.len() {
            while checked.len() < ops.len() {
                checked.push(*nowrap.last().unwrap());
            }
            let c = chars[i];
            let pos = Pos { line, col };
            let li = (line - 1) as usize;
            if c == '\n' {
                line += 1;
                col = 1;
                i += 1;
                prev = '\n';
                continue;
            }
            if c == '/' && chars.get(i + 1) == Some(&'/') {
                let mut j = i + 2;
                while j < chars.len() && chars[j] != '\n' {
                    j += 1;
                }
                let text: String = chars[i + 2..j].iter().collect();
                if let Some(a) = text.find('{') {
                    if text[a..].contains('}') {
                        diags.push(Diag::new(
                            Severity::Warning,
                            "annotation-in-comment",
                            pos,
                            "`{...}` inside a `//` comment is ignored; put annotations outside comments",
                        ));
                    }
                }
                line_comment[li] = text.trim().trim_end_matches('\r').to_string();
                col += (j - i) as u32;
                i = j;
                continue;
            }
            if c == '{' {
                let (mut l2, mut c2) = (line, col + 1);
                let mut j = i + 1;
                while j < chars.len() && chars[j] != '}' {
                    if chars[j] == '\n' {
                        l2 += 1;
                        c2 = 1;
                    } else {
                        c2 += 1;
                    }
                    j += 1;
                }
                if j >= chars.len() {
                    diags.push(Diag::new(
                        Severity::Error,
                        "unterminated-annotation",
                        pos,
                        "`{` annotation is never closed with `}`",
                    ));
                    break;
                }
                let text: String = chars[i + 1..j].iter().collect();
                match parse_annotation(&text) {
                    Ok(Annotated::Assert(a)) => {
                        let id = annots.len() as u32;
                        let mut ann = Annotation::plain(pos, text.trim().to_string(), a.conds, a.marks);
                        ann.kind = a.kind;
                        ann.modifies = a.modifies;
                        ann.modifies_spans = a.modifies_spans;
                        ann.reads = a.reads;
                        ann.reads_spans = a.reads_spans;
                        ann.decreases = a.decreases;
                        annots.push(ann);
                        ops.push(Op { kind: OpKind::Assert(id), pos });
                    }
                    Ok(Annotated::Layout(items)) => {
                        for (n, a) in items {
                            // The same name may name a field in layouts of different marks
                            // (used as F.m and K.m); anything else is a clash.
                            let clash = layout.iter().any(|(m, b): &(String, Addr)| {
                                *m == n && (b.base == a.base || b.base == Base::Abs || a.base == Base::Abs)
                            });
                            if clash {
                                diags.push(Diag::new(Severity::Error, "bad-annotation", pos, format!("cell name `{n}` is defined twice")));
                            } else {
                                layout.push((n, a));
                            }
                        }
                    }
                    Ok(Annotated::NoWrap(on)) => {
                        *nowrap.last_mut().unwrap() = on;
                        any_nowrap |= on;
                    }
                    Ok(Annotated::Config(ps)) => {
                        for (k, v) in ps {
                            pragmas.push((k, v, pos));
                        }
                    }
                    Err(e) => diags.push(Diag::new(Severity::Error, "bad-annotation", pos, e)),
                }
                line = l2;
                col = c2 + 1;
                i = j + 1;
                prev = '}';
                continue;
            }
            if c == '#' {
                ops.push(Op { kind: OpKind::Marker, pos });
            } else if let Some(cmd) = Cmd::from_char(c) {
                let next = chars.get(i + 1).copied().unwrap_or(' ');
                if matches!(cmd, Cmd::Out | Cmd::In) && prev.is_alphanumeric() {
                    diags.push(Diag::new(
                        Severity::Warning,
                        "prose-command",
                        pos,
                        format!(
                            "`{}` right after a word is executed as a BF command; if it is punctuation in a comment, move the comment after `//`",
                            c
                        ),
                    ));
                } else if cmd == Cmd::Dec && prev.is_alphabetic() && next.is_alphabetic() {
                    diags.push(Diag::new(
                        Severity::Warning,
                        "prose-command",
                        pos,
                        "`-` inside a word is executed as a BF command; move the comment after `//`",
                    ));
                }
                let idx = ops.len();
                ops.push(Op { kind: OpKind::Cmd(cmd), pos });
                // `>*91`: the command repeated 91 times.
                if chars.get(i + 1) == Some(&'*') {
                    let mut j = i + 2;
                    while j < chars.len() && chars[j].is_ascii_digit() {
                        j += 1;
                    }
                    let digits: String = chars[i + 2..j].iter().collect();
                    let repeatable = matches!(cmd, Cmd::Inc | Cmd::Dec | Cmd::Left | Cmd::Right | Cmd::Out);
                    match digits.parse::<usize>() {
                        Ok(n) if repeatable && (1..=1_000_000).contains(&n) => {
                            for _ in 1..n {
                                ops.push(Op { kind: OpKind::Cmd(cmd), pos });
                            }
                            prev = c;
                            col += (j - i) as u32;
                            i = j;
                            continue;
                        }
                        _ => diags.push(Diag::new(
                            Severity::Error,
                            "bad-repeat",
                            pos,
                            if repeatable {
                                format!("`{c}*` needs a count from 1 to 1000000 after it, like `{c}*12`")
                            } else {
                                format!("only `+ - < > .` can be repeated with `*N`, not `{c}`")
                            },
                        )),
                    }
                }
                match cmd {
                    Cmd::Open => {
                        stack.push(idx);
                        let on = *nowrap.last().unwrap();
                        nowrap.push(on);
                    }
                    Cmd::Close => match stack.pop() {
                        Some(o) => {
                            pairs.push((o, idx));
                            if nowrap.len() > 1 {
                                nowrap.pop();
                            }
                        }
                        None => diags.push(Diag::new(
                            Severity::Error,
                            "unmatched-close",
                            pos,
                            "`]` has no matching `[`",
                        )),
                    },
                    _ => {}
                }
            } else if c.is_whitespace() {
                if !line_prose[li].is_empty() && !line_prose[li].ends_with(' ') {
                    line_prose[li].push(' ');
                }
            } else {
                line_prose[li].push(c);
            }
            prev = c;
            col += 1;
            i += 1;
        }
        while checked.len() < ops.len() {
            checked.push(*nowrap.last().unwrap());
        }
        if !any_nowrap {
            checked.clear();
        }
        for &o in &stack {
            diags.push(Diag::new(Severity::Error, "unmatched-open", ops[o].pos, "`[` is never closed by `]`"));
        }
        let mut jump = vec![NONE; ops.len()];
        for &(o, c) in &pairs {
            jump[o] = c as u32;
            jump[c] = o as u32;
        }
        let mut parent = vec![NONE; ops.len()];
        let mut st: Vec<u32> = Vec::new();
        for (i, op) in ops.iter().enumerate() {
            let top = st.last().copied().unwrap_or(NONE);
            match op.kind {
                OpKind::Cmd(Cmd::Open) if jump[i] != NONE => {
                    parent[i] = top;
                    st.push(i as u32);
                }
                OpKind::Cmd(Cmd::Close) if jump[i] != NONE => {
                    parent[i] = top;
                    st.pop();
                }
                _ => parent[i] = top,
            }
        }
        let mut line_has_ops = vec![false; n];
        for op in &ops {
            line_has_ops[(op.pos.line - 1) as usize] = true;
        }
        for p in line_prose.iter_mut() {
            *p = p.trim().to_string();
        }
        // Names defined by several layouts are listed as MARK.name; then qualified
        // names in annotations are turned into plain addresses.
        let fields = layout;
        let mut layout: Vec<(String, Addr)> = Vec::new();
        for (n, a) in &fields {
            let shared = fields.iter().filter(|(m, _)| m == n).count() > 1;
            match (&a.base, shared) {
                (Base::Name(b), true) => layout.push((format!("{b}.{n}"), a.clone())),
                _ => layout.push((n.clone(), a.clone())),
            }
        }
        for ann in annots.iter_mut() {
            let mut err = None;
            for c in ann.conds.iter_mut() {
                let r = match &mut c.lhs {
                    Lhs::Expr(e) => qualify_expr(e, &fields),
                    Lhs::Range(a, b) => qualify_addr(a, &fields).and_then(|_| qualify_addr(b, &fields)),
                    Lhs::Span(a, b) => qualify_expr(a, &fields).and_then(|_| qualify_expr(b, &fields)),
                }
                .and_then(|_| qualify_expr(&mut c.rhs, &fields));
                err = err.or(r.err());
            }
            for (_, e) in ann.marks.iter_mut().filter_map(|(n, e)| e.as_mut().map(|e| (n, e))) {
                err = err.or(qualify_expr(e, &fields).err());
            }
            if let Some(e) = ann.decreases.as_mut() {
                err = err.or(qualify_expr(e, &fields).err());
            }
            for (a, b) in ann.modifies_spans.iter_mut().chain(ann.reads_spans.iter_mut()) {
                err = err.or(qualify_expr(a, &fields).err()).or(qualify_expr(b, &fields).err());
            }
            for (a, b) in ann.reads.iter_mut() {
                err = err.or(qualify_addr(a, &fields).err()).or(qualify_addr(b, &fields).err());
            }
            for (a, b) in ann.modifies.iter_mut().flatten() {
                err = err.or(qualify_addr(a, &fields).err()).or(qualify_addr(b, &fields).err());
                if let Base::Name(n) = &a.base {
                    // A bare layout name in `modifies` is that cell.
                    if a.off == 0 && *a == *b {
                        if let Ok(Some(t)) = lookup_name(n, &fields) {
                            if !n.contains('.') {
                                *a = t.clone();
                                *b = t;
                            }
                        }
                    }
                }
            }
            if let Some(e) = err {
                diags.push(Diag::new(Severity::Error, "bad-annotation", ann.pos, e));
            }
        }
        let contracts = link_contracts(&ops, &parent, &jump, &mut annots, &layout, &mut diags);
        diags.sort_by_key(|d| (d.line, d.col));
        Program {
            name: name.to_string(),
            lines,
            ops,
            jump,
            parent,
            annots,
            contracts,
            pragmas,
            layout,
            fields,
            checked,
            line_comment,
            line_prose,
            line_has_ops,
            diags,
        }
    }

    pub fn has_errors(&self) -> bool {
        self.diags.iter().any(|d| d.severity == Severity::Error)
    }

    /// A human label for the loop starting at op `open`, taken from nearby comments.
    pub fn loop_label(&self, open: usize) -> String {
        let l = (self.ops[open].pos.line - 1) as usize;
        let mut s = if !self.line_comment[l].is_empty() {
            self.line_comment[l].clone()
        } else if !self.line_prose[l].is_empty() {
            self.line_prose[l].clone()
        } else {
            // the nearest comment on the lines just above that have no code
            let mut k = l;
            let mut found = String::new();
            while k > 0 && l - k < 10 && !self.line_has_ops[k - 1] {
                k -= 1;
                if !self.line_comment[k].is_empty() {
                    found = self.line_comment[k].clone();
                    break;
                }
            }
            found
        };
        if s.chars().count() > 60 {
            s = s.chars().take(57).collect::<String>() + "...";
        }
        s
    }

    /// Enclosing loops of op `pc`, outermost first.
    pub fn enclosing(&self, pc: usize) -> Vec<usize> {
        let mut v = Vec::new();
        if pc >= self.ops.len() {
            return v;
        }
        let mut cur = if matches!(self.ops[pc].kind, OpKind::Cmd(Cmd::Close)) && self.jump[pc] != NONE {
            self.jump[pc]
        } else {
            self.parent[pc]
        };
        while cur != NONE {
            v.push(cur as usize);
            cur = self.parent[cur as usize];
        }
        v.reverse();
        v
    }

    /// Resolve "L" or "L:C" to the first op on line L at or after column C.
    /// Anything else is searched for in comments: each line whose comment contains
    /// the text gives a breakpoint at its first command (or the next command after it).
    pub fn resolve_locations(&self, spec: &str) -> Result<Vec<usize>, String> {
        let (l, c) = match spec.split_once(':') {
            Some((l, c)) => (l, Some(c)),
            None => (spec, None),
        };
        if let Ok(line) = l.trim().parse::<u32>() {
            let col: u32 = match c {
                Some(c) => c.trim().parse().map_err(|_| format!("bad location `{spec}` (use LINE, LINE:COL or comment text)"))?,
                None => 1,
            };
            return self
                .ops
                .iter()
                .position(|o| o.pos.line == line && o.pos.col >= col)
                .map(|i| vec![i])
                .ok_or_else(|| format!("no command on line {line} at or after column {col}"));
        }
        let mut found = Vec::new();
        for (li, com) in self.line_comment.iter().enumerate() {
            if com.contains(spec) {
                let line = li as u32 + 1;
                if let Some(i) = self.ops.iter().position(|o| o.pos.line >= line) {
                    if !found.contains(&i) {
                        found.push(i);
                    }
                }
            }
        }
        if found.is_empty() {
            return Err(format!("no `//` comment contains `{spec}`"));
        }
        Ok(found)
    }

    pub fn names(&self) -> crate::machine::FxMap<String, Addr> {
        self.layout.iter().cloned().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_commands_and_positions() {
        let p = Program::parse("t", "+ // comment, with. punctuation\n// copy x\n[->+<]\n[-] // clear");
        assert_eq!(p.ops.len(), 10);
        assert_eq!(p.ops[1].pos, Pos { line: 3, col: 1 });
        assert_eq!(p.jump[1], 6);
        assert!(p.diags.is_empty(), "{:?}", p.diags);
        assert_eq!(p.loop_label(1), "copy x");
        assert_eq!(p.loop_label(7), "clear");
    }

    #[test]
    fn reports_unmatched_brackets() {
        let p = Program::parse("t", "[[]\n]]");
        let codes: Vec<_> = p.diags.iter().map(|d| (d.code, d.line, d.col)).collect();
        assert_eq!(codes, vec![("unmatched-close", 2, 2)]);
        let p = Program::parse("t", "+[\n[]");
        assert_eq!(p.diags[0].code, "unmatched-open");
        assert_eq!((p.diags[0].line, p.diags[0].col), (1, 2));
    }

    #[test]
    fn parses_annotations() {
        let p = Program::parse("t", "{config cells=16 eof=keep}+{p=0 c=1 @0:3>=0 c!=','}");
        assert_eq!(p.pragmas.len(), 2);
        assert_eq!(p.annots[0].conds.len(), 4);
        assert_eq!(p.annots[0].conds[3].rhs, Expr::Int(',' as i64));
        let p = Program::parse("t", "{layout F: T=-1 N=+1}{mark F p=F+0 @+1:+8=0 T>=2 p%9=0}");
        assert!(p.diags.is_empty(), "{:?}", p.diags);
        assert_eq!(p.layout[0], ("T".to_string(), Addr { base: Base::Name("F".into()), off: -1 }));
        assert_eq!(p.annots[0].marks, vec![("F".to_string(), None)]);
        let q = Program::parse("t", "{mark G=p-3 (a<2)+(b=1)<=1 last='x'}");
        assert!(q.diags.is_empty(), "{:?}", q.diags);
        assert_eq!(q.annots[0].marks[0].0, "G");
        assert!(q.annots[0].marks[0].1.is_some());
        assert_eq!(p.annots[0].conds[0].rhs.name_plus_const(), Some(("F", 0)));
        assert_eq!(
            p.annots[0].conds[3].lhs,
            Lhs::Expr(Expr::Bin(BinOp::Mod, Box::new(Expr::Ptr), Box::new(Expr::Int(9))))
        );
        let p = Program::parse("t", "{x=1 =2}");
        assert_eq!(p.diags[0].code, "bad-annotation");
        let p = Program::parse("t", "+ // note {p=1}");
        assert_eq!(p.diags[0].code, "annotation-in-comment");
    }

    #[test]
    fn parses_arithmetic() {
        let p = Program::parse("t", "{a + b <= 1, (x-1)*2 != @F+3, p = F + 2, @+1:+3=0 c%2=1 -steps<0}");
        assert!(p.diags.is_empty(), "{:?}", p.diags);
        let t: Vec<_> = p.annots[0].conds.iter().map(|c| c.text.as_str()).collect();
        assert_eq!(t, vec!["a+b<=1", "(x-1)*2!=@F+3", "p=F+2", "@+1:+3=0", "c%2=1", "-steps<0"]);
        let c = &p.annots[0].conds[1];
        assert_eq!(c.rhs, Expr::At(Addr { base: Base::Name("F".into()), off: 3 }));
        assert_eq!(p.annots[0].conds[2].rhs.name_plus_const(), Some(("F", 2)));
        assert!(parse_cond("a+=1").is_err());
        assert!(parse_cond("(a+1=2").is_err());
        assert_eq!(parse_expr("2*3+4%3-10/3").unwrap().constant(), Some(4));
    }

    #[test]
    fn warns_about_prose_punctuation() {
        let p = Program::parse("t", "Hello, world.\n+");
        assert_eq!(p.diags.iter().filter(|d| d.code == "prose-command").count(), 2);
    }
}

/// Match `{requires}` with `{ensures}`, link `old(...)`, and work out which named
/// cells a contract may not change.
fn link_contracts(
    ops: &[Op],
    parent: &[u32],
    jump: &[u32],
    annots: &mut [Annotation],
    layout: &[(String, Addr)],
    diags: &mut Vec<Diag>,
) -> Vec<Contract> {
    let mut contracts = Vec::new();
    let mut stack: Vec<(usize, u32)> = Vec::new();
    for (i, op) in ops.iter().enumerate() {
        let OpKind::Assert(a) = op.kind else { continue };
        let kind = annots[a as usize].kind;
        if kind == AnnKind::Invariant {
            let ok = i > 0 && matches!(ops[i - 1].kind, OpKind::Cmd(Cmd::Open)) && jump[i - 1] != NONE;
            if !ok {
                diags.push(Diag::new(Severity::Error, "bad-annotation", op.pos, "{invariant} must come right after the `[` of its loop"));
            }
        }
        if kind == AnnKind::Requires {
            stack.push((i, a));
        }
        // Link old(...) to the innermost open contract.
        let uses_old = {
            let ann = &annots[a as usize];
            ann.conds.iter().any(|c| {
                c.rhs.has_old()
                    || match &c.lhs {
                        Lhs::Expr(e) => e.has_old(),
                        Lhs::Span(a, b) => a.has_old() || b.has_old(),
                        Lhs::Range(..) => false,
                    }
            }) || ann.marks.iter().any(|(_, e)| e.as_ref().is_some_and(|e| e.has_old()))
                || ann.decreases.as_ref().is_some_and(|e| e.has_old())
                || ann.modifies_spans.iter().any(|(a, b)| a.has_old() || b.has_old())
        };
        if uses_old {
            match stack.last() {
                Some(&(_, r)) if !(kind == AnnKind::Requires && r == a) => {
                    let mut olds = std::mem::take(&mut annots[r as usize].olds);
                    let ann = &mut annots[a as usize];
                    let mut err = None;
                    for (a, b) in ann.modifies_spans.iter_mut() {
                        err = err.or(a.link_olds(&mut olds).err()).or(b.link_olds(&mut olds).err());
                    }
                    for c in ann.conds.iter_mut() {
                        match &mut c.lhs {
                            Lhs::Expr(e) => err = err.or(e.link_olds(&mut olds).err()),
                            Lhs::Span(a, b) => err = err.or(a.link_olds(&mut olds).err()).or(b.link_olds(&mut olds).err()),
                            Lhs::Range(..) => {}
                        }
                        err = err.or(c.rhs.link_olds(&mut olds).err());
                    }
                    for e in ann.marks.iter_mut().filter_map(|(_, e)| e.as_mut()) {
                        err = err.or(e.link_olds(&mut olds).err());
                    }
                    if let Some(e) = ann.decreases.as_mut() {
                        err = err.or(e.link_olds(&mut olds).err());
                    }
                    annots[r as usize].olds = olds;
                    if let Some(e) = err {
                        diags.push(Diag::new(Severity::Error, "bad-annotation", op.pos, e));
                    }
                }
                _ => diags.push(Diag::new(
                    Severity::Error,
                    "bad-annotation",
                    op.pos,
                    "`old(...)` can only be used between a {requires ...} and its {ensures ...}",
                )),
            }
        }
        if kind == AnnKind::Ensures {
            match stack.pop() {
                Some((s, r)) if parent[s] == parent[i] => {
                    annots[r as usize].pair = a;
                    annots[a as usize].pair = r;
                    contracts.push(Contract { start: s, end: i, requires: r, ensures: a });
                }
                Some((s, _)) => diags.push(
                    Diag::new(
                        Severity::Error,
                        "unmatched-contract",
                        op.pos,
                        "{ensures} must be in the same loop body as its {requires}",
                    )
                    .related(ops[s].pos),
                ),
                None => diags.push(Diag::new(Severity::Error, "unmatched-contract", op.pos, "{ensures} has no {requires} before it")),
            }
        }
    }
    for (s, _) in stack {
        diags.push(Diag::new(Severity::Error, "unmatched-contract", ops[s].pos, "{requires} is never closed by an {ensures}"));
    }
    contracts.sort_by_key(|c| c.start);
    for c in &contracts {
        let (r, e) = (c.requires as usize, c.ensures as usize);
        let mods: Option<Vec<(Addr, Addr)>> = match (annots[r].modifies.clone(), annots[e].modifies.clone()) {
            (None, None) => None,
            (a, b) => Some(a.into_iter().chain(b).flatten().collect()),
        };
        annots[r].modifies = mods.clone();
        let extra = annots[e].modifies_spans.clone();
        annots[r].modifies_spans.extend(extra);
        let Some(mods) = mods else { continue };
        // Every cell the contract names, minus what it may modify, must stay unchanged.
        let mut named: Vec<(Addr, Addr)> = Vec::new();
        let mut spans: Vec<(Expr, Expr)> = Vec::new();
        for ann in [&annots[r], &annots[e]] {
            for c in &ann.conds {
                if let Lhs::Range(a, b) = &c.lhs {
                    named.push((a.clone(), b.clone()));
                }
                if let Lhs::Span(a, b) = &c.lhs {
                    if !spans.contains(&(a.clone(), b.clone())) && !a.has_old() && !b.has_old() {
                        spans.push((a.clone(), b.clone()));
                    }
                }
                let mut push = |x: &Expr| match x {
                    Expr::At(a) => named.push((a.clone(), a.clone())),
                    Expr::Name(n) => {
                        if let Some((_, a)) = layout.iter().find(|(m, _)| m == n) {
                            named.push((a.clone(), a.clone()));
                        }
                    }
                    _ => {}
                };
                if let Lhs::Expr(x) = &c.lhs {
                    x.walk(&mut push);
                }
                c.rhs.walk(&mut push);
            }
        }
        // Cells counted from the pointer mean different cells at the two ends; skip them.
        // Which of them `modifies` covers is decided when the requires runs.
        named.retain(|(a, _)| a.base != Base::Ptr);
        let _ = &mods;
        let mut keep: Vec<(Addr, Addr)> = Vec::new();
        for n in named {
            if !keep.contains(&n) {
                keep.push(n);
            }
        }
        annots[r].keep = keep;
        annots[r].keep_spans = spans;
    }
    contracts
}
