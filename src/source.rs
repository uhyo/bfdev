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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lhs {
    /// `p`: pointer position
    Ptr,
    /// `c`: current cell
    Cell,
    /// `@N`: cell at absolute index N
    At(i64),
    /// `@N:M`: every cell in N..=M
    Range(i64, i64),
    /// `steps`
    Steps,
    /// `out`: number of output bytes so far
    OutLen,
}

#[derive(Clone, Debug)]
pub struct Cond {
    pub lhs: Lhs,
    pub op: CmpOp,
    pub value: i64,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct Annotation {
    #[allow(dead_code)]
    pub pos: Pos,
    pub text: String,
    pub conds: Vec<Cond>,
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
    pub line_comment: Vec<String>,
    pub line_prose: Vec<String>,
    pub line_has_ops: Vec<bool>,
    pub diags: Vec<Diag>,
}

pub const NONE: u32 = u32::MAX;

pub enum Annotated {
    Assert(Vec<Cond>),
    Config(Vec<(String, String)>),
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
    let start = if toks[0] == "assert" { 1 } else { 0 };
    let conds = toks[start..].iter().map(|t| parse_cond(t)).collect::<Result<Vec<_>, _>>()?;
    if conds.is_empty() {
        return Err("empty assertion".into());
    }
    Ok(Annotated::Assert(conds))
}

pub fn parse_cond(s: &str) -> Result<Cond, String> {
    let s = s.trim();
    let k = s
        .find(['=', '!', '<', '>'])
        .ok_or_else(|| format!("`{s}`: expected a comparison such as p=3, c!=0 or @5:9=0"))?;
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
    let value = parse_value(rest.trim()).map_err(|e| format!("`{s}`: {e}"))?;
    Ok(Cond { lhs, op, value, text: s.to_string() })
}

fn parse_i64(s: &str) -> Result<i64, String> {
    s.trim().parse::<i64>().map_err(|_| format!("`{s}` is not an integer"))
}

fn parse_lhs(l: &str) -> Result<Lhs, String> {
    Ok(match l {
        "p" | "ptr" => Lhs::Ptr,
        "c" | "cell" => Lhs::Cell,
        "steps" => Lhs::Steps,
        "out" => Lhs::OutLen,
        _ if l.starts_with('@') => {
            let b = &l[1..];
            if let Some((a, c)) = b.split_once(':') {
                let (a, c) = (parse_i64(a)?, parse_i64(c)?);
                if a > c {
                    return Err("range start is after range end".into());
                }
                Lhs::Range(a, c)
            } else {
                Lhs::At(parse_i64(b)?)
            }
        }
        _ => return Err(format!("unknown left side `{l}` (use p, c, @N, @N:M, steps or out)")),
    })
}

fn parse_value(v: &str) -> Result<i64, String> {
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
        return Ok(c as i64);
    }
    if let Some(h) = v.strip_prefix("0x") {
        return i64::from_str_radix(h, 16).map_err(|_| format!("`{v}` is not a number"));
    }
    v.parse::<i64>().map_err(|_| format!("`{v}` is not a number"))
}

impl Program {
    pub fn parse(name: &str, src: &str) -> Program {
        let lines: Vec<String> = src.split('\n').map(|l| l.trim_end_matches('\r').to_string()).collect();
        let n = lines.len();
        let chars: Vec<char> = src.chars().collect();
        let mut ops: Vec<Op> = Vec::new();
        let mut annots = Vec::new();
        let mut pragmas = Vec::new();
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
                    Ok(Annotated::Assert(conds)) => {
                        let id = annots.len() as u32;
                        annots.push(Annotation { pos, text: text.trim().to_string(), conds });
                        ops.push(Op { kind: OpKind::Assert(id), pos });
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
        } else if l > 0 && !self.line_has_ops[l - 1] && !self.line_comment[l - 1].is_empty() {
            self.line_comment[l - 1].clone()
        } else {
            String::new()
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
    pub fn resolve_location(&self, spec: &str) -> Result<usize, String> {
        let (l, c) = match spec.split_once(':') {
            Some((l, c)) => (l, Some(c)),
            None => (spec, None),
        };
        let line: u32 = l.trim().parse().map_err(|_| format!("bad location `{spec}` (use LINE or LINE:COL)"))?;
        let col: u32 = match c {
            Some(c) => c.trim().parse().map_err(|_| format!("bad location `{spec}` (use LINE or LINE:COL)"))?,
            None => 1,
        };
        self.ops
            .iter()
            .position(|o| o.pos.line == line && o.pos.col >= col)
            .ok_or_else(|| format!("no command on line {line} at or after column {col}"))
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
        assert_eq!(p.annots[0].conds[3].value, ',' as i64);
        let p = Program::parse("t", "{x=1}");
        assert_eq!(p.diags[0].code, "bad-annotation");
    }

    #[test]
    fn warns_about_prose_punctuation() {
        let p = Program::parse("t", "Hello, world.\n+");
        assert_eq!(p.diags.iter().filter(|d| d.code == "prose-command").count(), 2);
    }
}
