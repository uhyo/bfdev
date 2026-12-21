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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lhs {
    /// `p`: pointer position
    Ptr,
    /// `p%N`: pointer position modulo N
    PtrMod(i64),
    /// `c`: current cell
    Cell,
    /// `@N`, `@+1`, `@F+3`, `name`: one cell
    At(Addr),
    /// `@N:M`, `@+1:+8`, `@F+1:F+8`: every cell in the range
    Range(Addr, Addr),
    /// `steps`
    Steps,
    /// `out`: number of output bytes so far
    OutLen,
}

/// Right-hand side of a comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rhs {
    Int(i64),
    /// `F+3`: the position recorded by `{mark F}`, plus an offset
    Mark(String, i64),
}

#[derive(Clone, Debug)]
pub struct Cond {
    pub lhs: Lhs,
    pub op: CmpOp,
    pub rhs: Rhs,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct Annotation {
    #[allow(dead_code)]
    pub pos: Pos,
    pub text: String,
    pub conds: Vec<Cond>,
    /// `{mark F}`: record the pointer position under this name.
    pub marks: Vec<String>,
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
    pub pragmas: Vec<(String, String, Pos)>,
    /// `{layout ...}` names: name -> address.
    pub layout: Vec<(String, Addr)>,
    pub line_comment: Vec<String>,
    pub line_prose: Vec<String>,
    pub line_has_ops: Vec<bool>,
    pub diags: Vec<Diag>,
}

pub const NONE: u32 = u32::MAX;

pub enum Annotated {
    Assert(Vec<Cond>, Vec<String>),
    Config(Vec<(String, String)>),
    Layout(Vec<(String, Addr)>),
}

fn tokenize(s: &str) -> Vec<String> {
    // Split on whitespace and commas, but keep 'x' character literals intact.
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_quote = false;
    let mut escaped = false;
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
        if c == '\'' {
            in_quote = true;
            cur.push(c);
        } else if c.is_whitespace() || c == ',' {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    matches!(cs.next(), Some(c) if c.is_ascii_alphabetic() || c == '_') && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

const RESERVED: [&str; 10] = ["p", "ptr", "c", "cell", "steps", "out", "mark", "assert", "config", "layout"];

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
    let mut i = if toks[0] == "assert" { 1 } else { 0 };
    while i < toks.len() {
        if toks[i] == "mark" {
            let n = toks.get(i + 1).ok_or("`mark` needs a name, e.g. {mark F}")?;
            if !is_ident(n) || RESERVED.contains(&n.as_str()) {
                return Err(format!("`{n}` cannot be used as a mark name"));
            }
            marks.push(n.clone());
            i += 2;
            continue;
        }
        conds.push(parse_cond(&toks[i])?);
        i += 1;
    }
    if conds.is_empty() && marks.is_empty() {
        return Err("empty assertion".into());
    }
    Ok(Annotated::Assert(conds, marks))
}

pub fn parse_cond(s: &str) -> Result<Cond, String> {
    let s = s.trim();
    let k = s
        .find(['=', '!', '<', '>'])
        .ok_or_else(|| format!("`{s}`: expected a comparison such as p=3, c!=0, @+1=0 or p=F+2"))?;
    let (l, r) = s.split_at(k);
    let (op, rest) = if let Some(x) = r.strip_prefix("==") {
        (CmpOp::Eq, x)
    } else if let Some(x) = r.strip_prefix("!=") {
        (CmpOp::Ne, x)
    } else if let Some(x) = r.strip_prefix("<=") {
        (CmpOp::Le, x)
    } else if let Some(x) = r.strip_prefix(">=") {
        (CmpOp::Ge, x)
    } else if let Some(x) = r.strip_prefix('=') {
        (CmpOp::Eq, x)
    } else if let Some(x) = r.strip_prefix('<') {
        (CmpOp::Lt, x)
    } else if let Some(x) = r.strip_prefix('>') {
        (CmpOp::Gt, x)
    } else {
        return Err(format!("`{s}`: bad operator"));
    };
    let lhs = parse_lhs(l.trim()).map_err(|e| format!("`{s}`: {e}"))?;
    let rhs = parse_rhs(rest.trim()).map_err(|e| format!("`{s}`: {e}"))?;
    Ok(Cond { lhs, op, rhs, text: s.to_string() })
}

fn parse_i64(s: &str) -> Result<i64, String> {
    s.trim().trim_start_matches('+').parse::<i64>().map_err(|_| format!("`{s}` is not an integer"))
}

/// `NAME`, `NAME+3`, `NAME-1` -> (NAME, offset)
fn split_name(s: &str) -> Option<(String, i64)> {
    let k = s.find(['+', '-']).unwrap_or(s.len());
    let (n, o) = s.split_at(k);
    if !is_ident(n) {
        return None;
    }
    let off = if o.is_empty() { 0 } else { o.parse::<i64>().ok()? };
    Some((n.to_string(), off))
}

fn parse_addr(a: &str) -> Result<Addr, String> {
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

fn parse_lhs(l: &str) -> Result<Lhs, String> {
    Ok(match l {
        "p" | "ptr" => Lhs::Ptr,
        "c" | "cell" => Lhs::Cell,
        "steps" => Lhs::Steps,
        "out" => Lhs::OutLen,
        _ if l.starts_with("p%") || l.starts_with("ptr%") => {
            let m = parse_i64(l.split_once('%').unwrap().1)?;
            if m <= 0 {
                return Err("the modulus must be positive".into());
            }
            Lhs::PtrMod(m)
        }
        _ if l.starts_with('@') => {
            let b = &l[1..];
            if let Some((a, c)) = b.split_once(':') {
                let (a, c) = (parse_addr(a)?, parse_addr(c)?);
                if a.base == c.base && a.off > c.off {
                    return Err("range start is after range end".into());
                }
                Lhs::Range(a, c)
            } else {
                Lhs::At(parse_addr(b)?)
            }
        }
        _ if is_ident(l) || split_name(l).is_some() => {
            let (n, off) = split_name(l).unwrap();
            Lhs::At(Addr { base: Base::Name(n), off })
        }
        _ => return Err(format!("unknown left side `{l}` (use p, p%N, c, @N, @+N, @F+N, a layout name, steps or out)")),
    })
}

fn parse_rhs(v: &str) -> Result<Rhs, String> {
    let chars: Vec<char> = v.chars().collect();
    if chars.len() >= 3 && chars[0] == '\'' && chars[chars.len() - 1] == '\'' {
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
        return Ok(Rhs::Int(c as i64));
    }
    if let Some(h) = v.strip_prefix("0x") {
        return i64::from_str_radix(h, 16).map(Rhs::Int).map_err(|_| format!("`{v}` is not a number"));
    }
    if let Ok(n) = v.parse::<i64>() {
        return Ok(Rhs::Int(n));
    }
    match split_name(v) {
        Some((n, off)) => Ok(Rhs::Mark(n, off)),
        None => Err(format!("`{v}` is not a number or a mark such as F+2")),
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
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        let (mut line, mut col) = (1u32, 1u32);
        let mut prev: char = '\n';
        let mut i = 0;
        while i < chars.len() {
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
                    Ok(Annotated::Assert(conds, marks)) => {
                        let id = annots.len() as u32;
                        annots.push(Annotation { pos, text: text.trim().to_string(), conds, marks });
                        ops.push(Op { kind: OpKind::Assert(id), pos });
                    }
                    Ok(Annotated::Layout(items)) => {
                        for (n, a) in items {
                            if layout.iter().any(|(m, _)| *m == n) {
                                diags.push(Diag::new(Severity::Error, "bad-annotation", pos, format!("cell name `{n}` is defined twice")));
                            } else {
                                layout.push((n, a));
                            }
                        }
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
                match cmd {
                    Cmd::Open => stack.push(idx),
                    Cmd::Close => match stack.pop() {
                        Some(o) => pairs.push((o, idx)),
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
        diags.sort_by_key(|d| (d.line, d.col));
        Program {
            name: name.to_string(),
            lines,
            ops,
            jump,
            parent,
            annots,
            pragmas,
            layout,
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

    pub fn names(&self) -> std::collections::HashMap<String, Addr> {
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
        assert_eq!(p.annots[0].conds[3].rhs, Rhs::Int(',' as i64));
        let p = Program::parse("t", "{layout F: T=-1 N=+1}{mark F p=F+0 @+1:+8=0 T>=2 p%9=0}");
        assert!(p.diags.is_empty(), "{:?}", p.diags);
        assert_eq!(p.layout[0], ("T".to_string(), Addr { base: Base::Name("F".into()), off: -1 }));
        assert_eq!(p.annots[0].marks, vec!["F".to_string()]);
        assert_eq!(p.annots[0].conds[0].rhs, Rhs::Mark("F".into(), 0));
        assert_eq!(p.annots[0].conds[3].lhs, Lhs::PtrMod(9));
        let p = Program::parse("t", "{x=1 =2}");
        assert_eq!(p.diags[0].code, "bad-annotation");
        let p = Program::parse("t", "+ // note {p=1}");
        assert_eq!(p.diags[0].code, "annotation-in-comment");
    }

    #[test]
    fn warns_about_prose_punctuation() {
        let p = Program::parse("t", "Hello, world.\n+");
        assert_eq!(p.diags.iter().filter(|d| d.code == "prose-command").count(), 2);
    }
}
