//! End-to-end tests of the bfdev command line.

use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output};

fn bfdev(args: &[&str]) -> Output {
    // Proofs are not remembered between tests (see proofs_are_remembered).
    Command::new(env!("CARGO_BIN_EXE_bfdev")).args(args).env("BFDEV_CACHE", "off").output().expect("run bfdev")
}

fn json(args: &[&str]) -> (Value, i32) {
    let mut a = vec!["--json"];
    a.extend_from_slice(args);
    let o = bfdev(&a);
    let text = String::from_utf8_lossy(&o.stdout);
    let v: Value = serde_json::from_str(text.lines().last().unwrap_or("")).unwrap_or_else(|e| panic!("bad JSON ({e}): {text}"));
    (v, o.status.code().unwrap())
}

fn temp(name: &str, src: &str) -> String {
    let dir = std::env::temp_dir().join(format!("bfdev-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::File::create(&p).unwrap().write_all(src.as_bytes()).unwrap();
    p.display().to_string()
}

#[test]
fn run_prints_program_output() {
    let o = bfdev(&["run", "examples/hello/hello.bf"]);
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "Hello World!\n");
}

#[test]
fn run_json_reports_status_and_steps() {
    let (v, code) = json(&["run", "examples/rev/rev.bf", "-i", "abc"]);
    assert_eq!(code, 0);
    assert_eq!(v["status"], "halt");
    assert_eq!(v["output"], "cba");
    assert_eq!(v["input_consumed"], 3);
}

#[test]
fn check_reports_bracket_locations() {
    let f = temp("bad.bf", "+[\n>[-]\n");
    let (v, code) = json(&["check", &f]);
    assert_eq!(code, 5);
    let d = &v["diagnostics"][0];
    assert_eq!(d["code"], "unmatched-open");
    assert_eq!((d["line"].as_u64(), d["col"].as_u64()), (Some(1), Some(2)));
}

#[test]
fn runtime_error_has_location_and_state() {
    let f = temp("neg.bf", "+>+\n<<");
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "negative_pointer");
    assert_eq!(v["state"]["at"]["line"], 2);
    assert_eq!(v["state"]["at"]["col"], 2);
    assert_eq!(v["state"]["ptr"], 0);
}

#[test]
fn infinite_loop_hits_the_step_limit() {
    let f = temp("inf.bf", "+[>+<]");
    let (v, code) = json(&["run", &f, "--max-steps", "1000"]);
    assert_eq!(code, 3);
    assert_eq!(v["status"], "limit");
    assert_eq!(v["state"]["loops"][0]["line"], 1);
}

#[test]
fn debug_stops_at_breakpoint_and_hit_count() {
    // the `.` on line 2 runs three times; stop at the second
    let f = temp("loop.bf", "+++[\n.-]");
    let (v, code) = json(&["debug", &f, "--break", "2:1", "--hit", "2"]);
    assert_eq!(code, 0);
    let s = &v["stops"][0];
    assert_eq!(s["reason"], "breakpoint");
    assert_eq!(s["cell"], 2);
    assert_eq!(s["output"]["len"], 1);
}

#[test]
fn debug_until_step_is_exact() {
    let (v, _) = json(&["debug", "bench/plain.bf", "--until-step", "12345"]);
    assert_eq!(v["mode"], "step");
    assert_eq!(v["stops"][0]["steps"], 12345);
}

#[test]
fn debug_condition_and_markers() {
    let f = temp("cond.bf", "++++#>+++++\n[-<+>]");
    let (v, _) = json(&["debug", &f, "--when", "@0==7", "--stops", "3"]);
    let reasons: Vec<_> = v["stops"].as_array().unwrap().iter().map(|s| s["reason"].as_str().unwrap().to_string()).collect();
    assert_eq!(reasons, vec!["marker", "condition", "halt"]);
    assert_eq!(v["stops"][1]["tape"]["cells"][0], 7);
}

#[test]
fn trace_emits_json_lines() {
    let o = bfdev(&["--json", "trace", "examples/rev/rev.bf", "-i", "ab", "--limit", "3"]);
    let lines: Vec<Value> = String::from_utf8_lossy(&o.stdout).lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines.len(), 4);
    assert_eq!(lines[1]["op"], ",");
    assert_eq!(lines[1]["cell"], 97);
    assert_eq!(lines[3]["end"], "truncated");
}

#[test]
fn example_tests_pass() {
    let (v, code) = json(&["test", "examples"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["failed"], 0);
}

#[test]
fn failing_test_is_reported() {
    let f = temp("t.bftest.toml", "[[case]]\nname = \"wrong\"\ncode = \"+++.\"\noutput = \"x\"\n");
    let (v, code) = json(&["test", &f]);
    assert_eq!(code, 4);
    assert_eq!(v["cases"][0]["failures"][0]["what"], "output");
}

#[test]
fn strip_leaves_portable_code() {
    let o = bfdev(&["strip", "examples/rev/rev.bf"]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), ">,[>,]<[.<]");
}

#[test]
fn config_pragma_and_flag_override() {
    let f = temp("cells.bf", "{config cells=16}-");
    let (v, _) = json(&["run", &f]);
    assert_eq!(v["state"]["cell"], 65535);
    let (v, _) = json(&["run", &f, "--cells", "8"]);
    assert_eq!(v["state"]["cell"], 255);
}

#[test]
fn annotate_shows_static_pointer() {
    let (v, _) = json(&["annotate", "examples/rev/rev.bf"]);
    let lines = v["lines"].as_array().unwrap();
    assert_eq!(lines[3]["start"], "0"); // `>,[>,]`
    assert_eq!(lines[3]["end"], Value::Null);
    assert_eq!(lines[4]["start"], Value::Null); // after an unbalanced loop
}

#[test]
fn marks_and_relative_cells_in_assertions() {
    // a frame that moves right by one each iteration; @F+1 is checked relative to the mark
    let f = temp("frame.bf", "+++[{mark F}>[-]<[->+<]>-{p=F+1 @F=0}]\n{@+0=0}");
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["state"]["marks"]["F"], 2);
    let bad = temp("frame-bad.bf", "+[{mark F}>{p=F+2}]");
    let (v, code) = json(&["run", &bad]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "assert_failed");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5, "{v}");
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}

#[test]
fn layout_names_show_in_dumps_and_conditions() {
    let f = temp("names.bf", "{layout F: acc=0 tmp=+1}\n{mark F}+++++[->+<]#\n>{p=F+1 tmp=5}");
    let (v, _) = json(&["debug", &f]);
    let s = &v["stops"][0];
    assert_eq!(s["reason"], "marker");
    assert_eq!(s["names"][1]["name"], "tmp");
    assert_eq!(s["names"][1]["value"], 5);
    let (v, _) = json(&["debug", &f, "--no-markers", "--when", "tmp>=3"]);
    assert_eq!(v["stops"][0]["names"][1]["value"], 3);
}

#[test]
fn break_by_comment_text() {
    let (v, code) = json(&["debug", "examples/decimal/decimal.bf", "-i", "*", "--break", "if hundreds"]);
    assert_eq!(code, 0);
    assert_eq!(v["stops"][0]["at"]["line"], 20);
    let o = bfdev(&["debug", "examples/decimal/decimal.bf", "--break", "no such comment"]);
    assert_eq!(o.status.code(), Some(2));
}

#[test]
fn non_utf8_output_is_escaped() {
    let f = temp("ff.bf", "-.");
    let (v, _) = json(&["run", &f]);
    assert_eq!(v["output"], "\\xff");
    let t = temp("ff.bftest.toml", &format!("[[case]]\nprogram = \"{f}\"\noutput_bytes = [255]\n"));
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn test_files_with_io_files_and_strict_tape() {
    let dir = std::path::Path::new(&temp("x", "")).parent().unwrap().to_path_buf();
    std::fs::write(dir.join("in.txt"), "hello").unwrap();
    std::fs::write(dir.join("out.txt"), "olleh").unwrap();
    let rev = std::fs::canonicalize("examples/rev/rev.bf").unwrap();
    let t = temp(
        "io.bftest.toml",
        &format!(
            "[[case]]\nprogram = \"{}\"\ninput_file = \"in.txt\"\noutput_file = \"out.txt\"\n\n\
             [[case]]\nname = \"strict\"\ncode = \"+>++\"\nexpect_tape = [1]\nrest_zero = true\n\n\
             [[case]]\nname = \"empty\"\ncode = \"+\"\n",
            rev.display()
        ),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4);
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert_eq!(cases[1]["ok"], false);
    assert!(cases[1]["failures"][0]["detail"].as_str().unwrap().contains("@0..@1"));
    assert_eq!(cases[2]["ok"], false);
    assert!(cases[2]["failures"][0]["detail"].as_str().unwrap().contains("checks nothing"));
}

#[test]
fn annotate_handles_closed_pipe() {
    use std::process::Stdio;
    let mut child = Command::new(env!("CARGO_BIN_EXE_bfdev"))
        .args(["annotate", "examples/decimal/decimal.bf"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    assert!(!String::from_utf8_lossy(&out.stderr).contains("panicked"));
}

#[test]
fn arithmetic_in_assertions_and_conditions() {
    let f = temp(
        "arith.bf",
        "{layout op=0 cl=1 sum=2}\n+>>+++<<{op + cl <= 1, sum = 3*(op+cl+2)-6, @0*10+@2 = 13}\n>+{op+cl<=1}",
    );
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 1, "{v}");
    assert_eq!(v["state"]["at"]["line"], 3);
    let note = v["error"]["note"].as_str().unwrap();
    assert!(note.contains("left side is 2") && note.contains("op(@0)=1") && note.contains("cl(@1)=1"), "{note}");
    let (v, _) = json(&["debug", &f, "--no-asserts", "--when", "op + cl >= 2"]);
    assert_eq!(v["stops"][0]["reason"], "condition");
    assert_eq!(v["stops"][0]["at"]["line"], 3);
    let bad = temp("arith-bad.bf", "{p = (1}");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "bad-annotation");
}

#[test]
fn region_tests_run_part_of_a_program() {
    let prog = temp(
        "region.bf",
        "{layout F: a=0 b=+1}\n,                    // read\n[->+<]               // move a to b\n{mark G}{p=G}\n>.                   // print b\n",
    );
    let t = temp(
        "region.bftest.toml",
        &format!(
            r#"program = "{prog}"
[[case]]
name = "move only"
from = "move a to b"
until = "print b"
marks = {{ F = 3 }}
ptr = 3
tape_at = {{ a = 7, "F+1" = 2 }}
expect_at = {{ b = 9, "3" = 0 }}
expect_ptr = 3

[[case]]
name = "ambiguous text"
from = "b"
expect_ptr = 0

[[case]]
name = "line numbers"
from = 3
until = "{{mark G}}"
tape = [5]
expect_at = {{ "1" = 5 }}
"#
        ),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4, "{v}");
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert!(cases[1]["failures"][0]["detail"].as_str().unwrap().contains("is on 3 lines"), "{v}");
    assert_eq!(cases[2]["ok"], true, "{v}");
}

#[test]
fn expect_at_reports_named_cells() {
    let t = temp(
        "at.bftest.toml",
        r#"[[case]]
code = "{layout x=2} >>+++"
expect_at = { x = 4 }
"#,
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4);
    let f = &v["cases"][0]["failures"][0];
    assert_eq!(f["expected"], "x(@2)=4");
    assert_eq!(f["actual"], "x(@2)=3");
}

#[test]
fn debug_says_when_a_breakpoint_is_never_reached() {
    let f = temp("never.bf", "+[-]\n>[\n+ // skipped\n]\n");
    let o = bfdev(&["debug", &f, "--break", "skipped"]);
    let text = String::from_utf8_lossy(&o.stdout);
    assert!(text.contains("never reached --break skipped"), "{text}");
    let o = bfdev(&["debug", &f, "--when", "c=5"]);
    assert!(String::from_utf8_lossy(&o.stdout).contains("--when c=5 never became true"));
}

#[test]
fn dumps_show_input_and_the_latest_frame() {
    let f = temp(
        "frames.bf",
        "{layout A: x=0}\n{layout B: y=0}\n,>,{mark A}>{mark B}#\n",
    );
    let o = bfdev(&["debug", &f, "-i", "ab"]);
    let text = String::from_utf8_lossy(&o.stdout);
    assert!(text.contains("input: 2 of 2 bytes read, last byte read \"b\""), "{text}");
    assert!(text.contains("names [frame B]: y(@2)=0 (+1 of other marks: --all-names)"), "{text}");
    let o = bfdev(&["debug", &f, "-i", "ab", "--all-names"]);
    assert!(String::from_utf8_lossy(&o.stdout).contains("names: x(@1)=98 y(@2)=0"));
}

#[test]
fn strip_notes_dropped_config() {
    let f = temp("cfg.bf", "{config cells=16}+.");
    let o = bfdev(&["strip", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "+.");
    assert!(String::from_utf8_lossy(&o.stderr).contains("cells=16"));
}

#[test]
fn repeat_counts_expand_to_commands() {
    let f = temp("rep.bf", "+*65.>*3{p=3}<*2-*2");
    let o = bfdev(&["run", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "A");
    let o = bfdev(&["strip", &f]);
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), format!("{}.>>><<--", "+".repeat(65)));
    let (v, code) = json(&["check", &temp("rep2.bf", "[*3]>*0")]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "bad-repeat");
    assert_eq!(v["diagnostics"][1]["code"], "bad-repeat");
}

#[test]
fn mark_with_offset_anchors_an_unknown_pointer() {
    let f = temp("anchor.bf", "+[>+<-]\n,[>]\n{mark E=p+3}\n>>>{p=E+1}\n");
    let (v, code) = json(&["check", &f]);
    assert_eq!(code, 5, "{v}");
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}

#[test]
fn expression_and_range_keys_in_tests() {
    let t = temp(
        "keys.bftest.toml",
        r#"[[case]]
code = "{layout F: a=1} ,>,"
marks = { F = 2 }
tape_at = { "F+1:F+3" = 7 }
input = "xy"
expect_read = 2
expect_at = { "0" = 120, "1" = 121, "F*2-1:F+3" = 7 }
rest_zero = true

[[case]]
code = "+>++"
expect_at = { "0" = 1 }
rest_zero = true
"#,
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 4, "{v}");
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases[0]["ok"], true, "{v}");
    assert_eq!(cases[1]["failures"][0]["expected"], "@1=0");
}

#[test]
fn qualified_layout_names() {
    // Two layouts share the field name m; K.cy applies F's offset for cy at mark K.
    let f = temp(
        "qual.bf",
        "{layout F: m=0 cy=1}\n{layout K: m=-2 d=3}\n+>++{mark F}>>>+++{mark K}<<<\n{F.m=2 K.m=0 @K.m+1=0 K.cy=0 @K.d-3=3}\n",
    );
    let (v, code) = json(&["run", &f]);
    assert_eq!(code, 0, "{v}");
    let amb = temp("amb.bf", "{layout F: m=0}{layout K: m=1}{mark F}{mark K}{m=0}");
    let (v, code) = json(&["check", &amb]);
    assert_eq!(code, 5);
    assert!(v["diagnostics"][0]["message"].as_str().unwrap().contains("F.m, K.m"), "{v}");
    let t = temp(
        "qual.bftest.toml",
        &format!("[[case]]\nprogram = \"{f}\"\nexpect_at = {{ \"K.d\" = 0, \"F.cy\" = 0, \"F.m\" = 2 }}\n"),
    );
    let (v, code) = json(&["test", &t]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn nowrap_regions_fault_instead_of_wrapping() {
    // Inside the loop body {nowrap} is in force; after the loop, + wraps again.
    let f = temp("nowrap.bf", "+*255>+[<{nowrap}->-]<+++.\n");
    let o = bfdev(&["run", &f]);
    assert_eq!(o.status.code(), Some(0), "{}", String::from_utf8_lossy(&o.stdout));
    assert_eq!(o.stdout, vec![1u8]);
    let g = temp("nowrap2.bf", "+*250{nowrap}+*10\n");
    let (v, code) = json(&["run", &g]);
    assert_eq!(code, 1);
    assert_eq!(v["error"]["kind"], "overflow");
    assert_eq!(v["state"]["at"]["col"], 14);
    assert_eq!(v["steps"], 255);
}

#[test]
fn if_zero_idiom_is_tracked() {
    // >+<[>-]>[- ... >]<< runs its body at most once and ends where it began.
    let ok = temp("if.bf", ",>>+<[>-]>[-<<<+>>>>]<<{p=1}\n");
    let (v, code) = json(&["check", &ok]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["diagnostics"].as_array().map(|a| a.len()), Some(0), "{v}");
    let bad = temp("if2.bf", ",>>+<[>-]>[-<<<+>>>>]<<{p=2}\n");
    let (v, code) = json(&["check", &bad]);
    assert_eq!(code, 5);
    assert_eq!(v["diagnostics"][0]["code"], "pointer-mismatch");
}

fn have_solver() -> bool {
    Command::new("z3").arg("-version").output().is_ok_and(|o| o.status.success())
}

#[test]
fn contracts_are_checked_at_run_time() {
    // The requires blames the caller ...
    let (v, code) = json(&["run", "examples/contracts/divmod.bf", "--tape", "5,0,1"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("{requires"), "{v}");
    // ... the ensures blames the code, with old(...) values saved at the requires.
    let f = temp("ens.bf", "{requires mark F}[->+<]{ensures p=F @F+1=old(@F)}\n");
    let (v, code) = json(&["run", &f, "--tape", "3,4"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("@F+1=old(@F)"), "{v}");
    let (_, code) = json(&["run", &f, "--tape", "3,0"]);
    assert_eq!(code, 0);
    // modifies: a named cell outside it must not change.
    let g = temp("mods.bf", "{layout F: a=0 b=1}{requires mark F b>=0 modifies a}[->+<]{ensures a=0}\n");
    let (v, code) = json(&["run", &g, "--tape", "3,4"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("not list it in `modifies`"), "{v}");
}

#[test]
fn contract_syntax_errors() {
    for (src, want) in [
        ("{ensures c=0}", "no {requires}"),
        ("{requires c=0}+", "never closed"),
        ("{p=old(c)}", "only be used between"),
        ("+[-{invariant c>0}]", "right after the `[`"),
        ("{requires mark F}[{ensures p=F}]", "same loop body"),
    ] {
        let f = temp("syn.bf", src);
        let (v, code) = json(&["check", &f]);
        assert_eq!(code, 5, "{src}: {v}");
        assert!(v["diagnostics"][0]["message"].as_str().unwrap().contains(want), "{src}: {v}");
    }
}

#[test]
fn prove_runs_every_input() {
    let (v, code) = json(&["prove", "examples/contracts/divmod.bf", "examples/decimal/decimal.bf", "--method", "exhaustive"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["proved"], 3);
    assert_eq!(v["contracts"][0]["method"], "exhaustive");
    assert_eq!(v["contracts"][0]["cases"], 65024);
}

#[test]
fn prove_finds_counterexamples_and_frame_violations() {
    // The classic divmod with d >= 1 fails for d = 1.
    let src = std::fs::read_to_string("examples/contracts/divmod.bf").unwrap().replace("d>=2", "d>=1");
    let f = temp("divmod1.bf", &src);
    let (v, code) = json(&["prove", &f]);
    assert_eq!(code, 4, "{v}");
    let c = &v["contracts"][0];
    assert_eq!(c["status"], "failed");
    // The solver finds it first now (it follows the loop pass by pass); running every
    // input finds 255 failing cases.
    let (w, _) = json(&["prove", &f, "--method", "exhaustive"]);
    assert_eq!(w["contracts"][0]["failing_cases"], 255);
    let d = c["inputs"].as_array().unwrap().iter().find(|x| x["name"] == "d").unwrap();
    assert_eq!(d["value"], 1);
    // Without @D+6 in the requires, the routine reads a cell the contract does not name.
    let src = std::fs::read_to_string("examples/contracts/divmod.bf").unwrap().replace("@D+3:D+6=0", "@D+3:D+5=0");
    let g = temp("divmod6.bf", &src);
    let (v, code) = json(&["prove", &g]);
    assert_eq!(code, 4, "{v}");
    let m = v["contracts"][0]["message"].as_str().unwrap();
    assert!(m.contains("@D+6, which the contract") && m.contains("not name"), "{v}");
}

#[test]
fn prove_smt_runs_inputs_before_blaming_invariants() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    let src = |req: &str, code: &str| format!("{{layout M: a=0}}\n{{requires mark M {req} modifies a}}\n{code}\n{{ensures a=0}}\n");
    // `--` from an odd value never reaches 0 (1, 255, 253, ...). The solver's example
    // (a=0) passes when run; the cells where its condition fails (a=1) do not finish.
    let f = temp("odd.bf", &src("a<=5", "[{invariant a<=255} --]"));
    let (v, code) = json(&["prove", &f, "--method", "smt", "--no-cache"]);
    assert_eq!(code, 4, "{v}");
    let c = &v["contracts"][0];
    let msg = c["message"].as_str().unwrap();
    assert!(msg.contains("may not finish") && msg.contains("did not finish within"), "{v}");
    assert!(!msg.contains("decreases") && !msg.contains("too little"), "{v}");
    assert_eq!(c["inputs"][0]["value"].as_i64().unwrap() % 2, 1, "{v}");
    // The same with an invariant that breaks: the break is reported as a real failure.
    let f = temp("odd5.bf", &src("a<=5", "[{invariant a<=5} --]"));
    let (v, code) = json(&["prove", &f, "--method", "smt", "--no-cache"]);
    assert_eq!(code, 4, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("fails when run"), "{v}");
    // Here neither the solver's example nor those cells fail, so every input is run.
    let f = temp("odd2.bf", &src("a>=2 a<=9", "++[{invariant a<=255} --]"));
    let (v, code) = json(&["prove", &f, "--method", "smt", "--no-cache"]);
    assert_eq!(code, 4, "{v}");
    let c = &v["contracts"][0];
    assert_eq!(c["failing_cases"], 4, "{v}");
    assert!(c["message"].as_str().unwrap().contains("running every input, 4 of 8 fail; first: a=3: did not finish"), "{v}");
    // With too many inputs to run them all, it is not proved, and both causes are named.
    let (v, code) = json(&["prove", &f, "--method", "smt", "--no-cache", "--max-cases", "2"]);
    assert_eq!(code, 6, "{v}");
    let msg = v["contracts"][0]["message"].as_str().unwrap();
    assert!(msg.contains("passes when run") && msg.contains("say too little") && msg.contains("another input may fail"), "{v}");
    // Every input passes: then the invariant is what says too little.
    let g = temp(
        "weak.bf",
        "{layout M: a=0 b=1}\n{requires mark M a<=5 b=0 modifies a b}\n[{invariant a<=5} ->+<]\n{ensures p=M a=0 b=old(a)}\n",
    );
    let (v, code) = json(&["prove", &g, "--method", "smt", "--no-cache"]);
    assert_eq!(code, 6, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("every input passes when run, so they say too little"), "{v}");
}

#[test]
fn prove_with_smt() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    let (v, code) = json(&["prove", "examples/contracts/multiply.bf", "examples/contracts/max.bf", "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["contracts"][0]["method"], "smt");
    // A broken multiply: the restore loop moves one cell too far.
    let src = std::fs::read_to_string("examples/contracts/multiply.bf").unwrap().replace(">>[-<<+>>]", ">>[-<<<+>>>]");
    let f = temp("mulbug.bf", &src);
    // The solver alone sees that the invariant breaks. Its example input may pass when
    // run (the break needs a pass of the loop), so other inputs are run before it is
    // called a failure.
    let (v, code) = json(&["prove", &f, "--method", "smt"]);
    assert_eq!(code, 4, "{v}");
    let msg = v["contracts"][0]["message"].as_str().unwrap();
    assert!(msg.contains("may break the invariant") && msg.contains("fail"), "{v}");
    // The default fails it too, and running every input finds all the failing ones.
    let (v, code) = json(&["prove", &f]);
    assert_eq!(code, 4, "{v}");
    let (v, code) = json(&["prove", &f, "--method", "exhaustive"]);
    assert_eq!(code, 4, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("first: a=1 b=1"), "{v}");
    // A loop that is not a known pattern and has no invariant cannot be proved.
    let g = temp("noinv.bf", "{layout M: a=0 b=1 t=2}{requires mark M t=0 modifies a b t}[->[->+<]<]{ensures p=M a=0}\n");
    let (v, code) = json(&["prove", &g, "--method", "smt"]);
    assert_eq!(code, 6, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("needs an {invariant"), "{v}");
    // Clear, move and "if" loops need no invariant.
    let h = temp("if.bf", "{layout F: x=0 y=1}{requires mark F}[>+<[-]]{ensures p=F x=0 y=(old(y)+(old(x)!=0))%256}\n");
    let (v, code) = json(&["prove", &h, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn inner_contracts_are_summaries() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    // The outer contract is proved by the solver using the two divmod contracts,
    // which are proved by running every input (their loops move the pointer).
    let (v, code) = json(&["prove", "examples/contracts/digits.bf", "--line", "9"]);
    assert_eq!(code, 0, "{v}");
    let c = v["contracts"].as_array().unwrap();
    assert_eq!(c.len(), 3, "the inner contracts are proved too: {v}");
    assert_eq!(c[0]["method"], "smt");
    assert_eq!(c[0]["uses"].as_array().unwrap().len(), 2);
    assert_eq!(c[1]["method"], "exhaustive");
    // If an inner contract is wrong, the outer proof does not count.
    let src = std::fs::read_to_string("examples/contracts/digits.bf").unwrap().replace("@D+8=old(@D+4)/10 ", "@D+8=old(@D+4)/10+1 ");
    let f = temp("digits-bad.bf", &src);
    let (v, code) = json(&["prove", &f]);
    assert_eq!(code, 4, "{v}");
    assert_ne!(v["contracts"][0]["status"], "proved", "{v}");
    assert_eq!(v["contracts"][2]["status"], "failed", "{v}");
}

#[test]
fn ranges_with_expression_ends_and_next0() {
    // At run time: @F:p-1 and next0 are evaluated like any condition.
    let f = temp("span.bf", "{requires mark F}[[-]>]{ensures p=old(next0(F)) @F:p-1=0 @(p)=0}\n");
    let (v, code) = json(&["run", &f, "--tape", "3,4,5,0,9"]);
    assert_eq!(code, 0, "{v}");
    let g = temp("span2.bf", "{requires mark F}[[-]>>]{ensures p=old(next0(F))}\n");
    let (v, code) = json(&["run", &g, "--tape", "3,4,5,0,9"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("p=old(next0(F))"), "{v}");
}

#[test]
fn prove_loops_that_move_the_pointer() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    let (v, code) = json(&["prove", "examples/contracts/strings.bf"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["proved"], 2);
    // Cells past the pointer keep their values, so the invariant needs less than the
    // example states; but stepping two cells per pass can jump over the terminator.
    let src = std::fs::read_to_string("examples/contracts/strings.bf").unwrap();
    let weak = temp("strings-weak.bf", &src.replace(" @(old(next0(S)))=0", "").replace(" @p:old(next0(S))-1!=0", ""));
    let (v, code) = json(&["prove", &weak]);
    assert_eq!(code, 0, "{v}");
    let f = temp("strings-bad.bf", &src.replace("[-]>  ", "[-]>> "));
    let (v, code) = json(&["prove", &f]);
    assert_eq!(code, 4, "{v}");
    assert!(v["contracts"][1]["message"].as_str().unwrap().contains("may break the invariant"), "{v}");
    // A scan over cells the contract does not name fails.
    let g = temp("scan-unnamed.bf", "{requires mark F reads @F:F+3}[>]{ensures p>=F}\n");
    let (v, code) = json(&["prove", &g, "--method", "smt"]);
    assert_eq!(code, 4, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("does not name"), "{v}");
    // A loop that moves the pointer needs `decreases`.
    let d = temp("nodec.bf", &src.replace(" decreases old(next0(S))-p", ""));
    let (v, code) = json(&["prove", &d]);
    assert_eq!(code, 6, "{v}");
    assert!(v["contracts"][1]["message"].as_str().unwrap().contains("needs `decreases e`"), "{v}");
    // Exhaustive cannot try every length.
    let (v, code) = json(&["prove", "examples/contracts/strings.bf", "--method", "exhaustive"]);
    assert_eq!(code, 6, "{v}");
    assert!(v["contracts"][0]["message"].as_str().unwrap().contains("length depends on the input"), "{v}");
    // The start position is never so large that F-1 wraps around (found by comparing methods).
    let w = temp("wrap.bf", "{requires mark F @F-1=0 modifies @F-1:F}\n--\n{ensures p>F-1}\n");
    let (v, code) = json(&["prove", &w, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    // A stride-3 scan needs no invariant either.
    let h = temp("scan3.bf", "{requires mark F reads @F:F+30 @F+30=0}[>>>]{ensures p>=F p<=F+30 (p-F)%3=0 @(p)=0}\n");
    let (v, code) = json(&["prove", &h]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn prove_fixes_from_the_second_dogfooding_round() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    // An inner contract inside an if-shaped loop keeps its ensures.
    let f = temp("inner-in-if.bf", "{requires mark W @W+1=0 modifies @W:W+1}\n>+<\n>[-<\n{requires p=W modifies @W}\n+\n{ensures p=W @W=(old(@W)+1)%256}\n>]<\n{ensures p=W @W=(old(@W)+1)%256}\n");
    let (v, code) = json(&["prove", &f, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    let g = temp("inner-in-if-bad.bf", "{requires mark W @W+1=0 modifies @W:W+1}\n>+<\n>[-<\n{requires p=W modifies @W}\n+\n{ensures p=W @W=(old(@W)+1)%256}\n>]<\n{ensures p=W @W=(old(@W)+2)%256}\n");
    let (v, code) = json(&["prove", &g, "--method", "smt"]);
    assert_eq!(code, 4, "{v}");
    // Counterexamples of the array method show cell values, not positions.
    let h = temp("cex.bf", "{requires mark R @R+1=0 reads @R modifies @R+1:R+2}\n>+<[{invariant p>=R p<=R+1 (p=R)<=(@R+1=1) (p=R+1)<=(@R+1=0) decreases R+1-p}>-]\n{ensures @R+2=7}\n");
    let (v, code) = json(&["prove", &h]);
    assert_eq!(code, 4, "{v}");
    let ins = v["contracts"][0]["inputs"].as_array().unwrap();
    assert!(ins.iter().all(|i| i["value"].as_i64().unwrap() < 256), "{v}");
    // A moving inner loop changes only the cells it can reach.
    let k = temp("reach.bf", "{requires mark C @C+2=0 @C+3=0 modifies @C:C+3}\n[{invariant p=C @C+2=0 @C+3=0 decreases @C}\n  ->>+<\n  [{invariant @C+2=(p=C+1) @C+3=0 (p=C+1)+(p=C+2)=1 decreases C+2-p}>-]>\n  [{invariant @C+2=(p=C+2) @C+3=0 (p=C+2)+(p=C+3)=1 decreases C+3-p}->]\n  <<<\n]\n{ensures p=C @C=0 @C+2=0 @C+3=0}\n");
    let (v, code) = json(&["prove", &k, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    let m = temp("reach-bad.bf", "{requires mark S @S-1=0 @S+1=5 @S+2=0 modifies @S-1:S+2}\n+[{invariant p>=S p<=S+2 (p=S)<=(@S+1=5) @(S+2)=0 decreases S+2-p}[-]>]\n{ensures @S+1=5}\n");
    let (v, code) = json(&["prove", &m]);
    assert_eq!(code, 4, "{v}");
}

#[test]
fn logic_operators_in_conditions() {
    // && || => ! min max, at run time.
    let f = temp("logic.bf", "{requires mark R @R!=0 @R+1=0 reads @R modifies @R+1:R+2}\n>+<[{invariant p>=R && p<=R+1 p=R=>@R+1=1 p=R+1 => (@R+1=0 && @R!=0) decreases R+1-p}>-]\n{ensures @R+1=0 max(@R,@R+1)=@R min(@R,3)<=3 !(@R+2!=old(@R+2)) (@R=0 || @R+1=0)}\n");
    let (v, code) = json(&["run", &f, "--tape", "3,0,7"]);
    assert_eq!(code, 0, "{v}");
    let (v, code) = json(&["run", &f, "--tape", "0,0,7"]);
    assert_eq!(code, 1, "{v}");
    let (v, code) = json(&["check", &f]);
    assert_eq!(code, 0, "{v}");
    if have_solver() {
        let (v, code) = json(&["prove", &f]);
        assert_eq!(code, 0, "{v}");
        assert_eq!(v["contracts"][0]["method"], "smt", "{v}");
        let (v, code) = json(&["prove", &f, "--method", "exhaustive"]);
        assert_eq!(code, 0, "{v}");
        let g = temp("logic-bad.bf", "{requires mark R @R+1=0 reads @R modifies @R+1}\n{ensures @R=0 => @R+1=1}\n");
        let (v, code) = json(&["prove", &g]);
        assert_eq!(code, 4, "{v}");
    }
    // A bad formula is reported.
    let h = temp("logic-err.bf", "{p=0 &&}\n");
    let (_, code) = json(&["check", &h]);
    assert_eq!(code, 5);
}

#[test]
fn exhaustive_with_marks_set_outside_the_contract() {
    // Marks the rest of the program uses must not upset the run of one contract.
    let f = temp("slot.bf", "{mark W}\n>\n{requires mark C @C+1=0 modifies @C:C+1}\n[{invariant p=C @C+1+@C=old(@C)}->+<]\n{ensures p=C @C=0 @C+1=old(@C)}\n<{p=W}\n");
    let (v, code) = json(&["prove", &f, "--method", "exhaustive"]);
    assert_eq!(code, 0, "{v}");
}

#[test]
fn prove_reuses_identical_contracts_and_follows_short_loops() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    // The same routine written twice is proved once.
    let routine = "{requires mark X @X+1:X+3=0 modifies @X+1:X+3}\n>+<[>-]>[->>+<]<<\n{ensures p=X @X+3=(old(@X)=0) @X+1:X+2=0}\n";
    let f = temp("twice.bf", &format!("{routine}>>>>\n{routine}"));
    let (v, code) = json(&["prove", &f, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    let msgs: Vec<&str> = v["contracts"].as_array().unwrap().iter().map(|c| c["message"].as_str().unwrap()).collect();
    assert!(msgs.iter().any(|m| m.starts_with("the same code and contract as")), "{v}");
    // The if-zero idiom needs no invariant: both of its loops stop after one pass.
    let g = temp("ifzero.bf", routine);
    let (v, code) = json(&["prove", &g, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    // Nor does a counter set to a small number.
    let h = temp("counter.bf", "{requires mark C @C+1=0 modifies @C:C+1}\n>++++++++[-<------>]<\n{ensures p=C @C=(old(@C)+208)%256 @C+1=0}\n");
    let (v, code) = json(&["prove", &h, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    // A wrong claim about such a loop still fails.
    let k = temp("counter-bad.bf", "{requires mark C @C+1=0 modifies @C:C+1}\n>++++++++[-<------>]<\n{ensures p=C @C=(old(@C)+200)%256}\n");
    let (v, code) = json(&["prove", &k, "--method", "smt"]);
    assert_eq!(code, 4, "{v}");
    // A loop that runs as often as an input says still asks for an invariant.
    let m = temp("count-input.bf", "{requires mark C @C+1=0 modifies @C:C+1}\n[->+<]>[-<+>]<[->+<]\n{ensures p=C @C=0 @C+1=old(@C)}\n");
    let (v, code) = json(&["prove", &m, "--method", "smt"]);
    assert_eq!(code, 0, "{v}");
    let n = temp("count-input2.bf", "{requires mark C @C+1:C+2=0 modifies @C:C+2}\n[->>+<[-]<]\n{ensures p=C @C=0 @C+2=old(@C)}\n");
    let (v, code) = json(&["prove", &n, "--method", "smt"]);
    assert_eq!(code, 6, "{v}");
}

#[test]
fn compiled_contracts_still_report_failures() {
    // Contracts now take the fast evaluator; a broken one must still be caught.
    let f = temp("rt.bf", "{requires mark C @C+1=0 modifies @C}\n[->+<]\n{ensures p=C @C=0}\n");
    let (v, code) = json(&["run", &f, "--tape", "3,0"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("modifies"), "{v}");
    let g = temp("rt-ok.bf", "{requires mark C @C+1=0 modifies @C:C+1}\n[->+<]\n{ensures p=C @C=0 @C+1=old(@C)}\n");
    let (v, code) = json(&["run", &g, "--tape", "3,0"]);
    assert_eq!(code, 0, "{v}");
    let h = temp("rt-bad.bf", "{requires mark C @C+1=0 modifies @C:C+1}\n[->+<]\n{ensures p=C @C=0 @C+1=old(@C)+1}\n");
    let (v, code) = json(&["run", &h, "--tape", "3,0"]);
    assert_eq!(code, 1, "{v}");
    assert!(v["error"]["message"].as_str().unwrap().contains("@C+1=old(@C)+1"), "{v}");
}

#[test]
fn proofs_are_remembered() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    let cache = std::env::temp_dir().join(format!("bfdev-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cache);
    let prove = |f: &str, extra: &[&str]| -> Value {
        let mut a = vec!["--json", "prove", f];
        a.extend_from_slice(extra);
        let o = Command::new(env!("CARGO_BIN_EXE_bfdev")).args(&a).env("BFDEV_CACHE", &cache).output().unwrap();
        assert_eq!(o.status.code(), Some(0), "{}", String::from_utf8_lossy(&o.stdout));
        serde_json::from_str(String::from_utf8_lossy(&o.stdout).lines().last().unwrap()).unwrap()
    };
    let cached = |v: &Value| -> Vec<bool> { v["contracts"].as_array().unwrap().iter().map(|c| c["cached"] == true).collect() };
    let src = std::fs::read_to_string("examples/contracts/digits.bf").unwrap();
    let f = temp("cached.bf", &src);
    // The outer contract (line 9) uses the two divmods as summaries.
    assert_eq!(cached(&prove(&f, &[])), [false, false, false]);
    let v = prove(&f, &[]);
    assert_eq!(cached(&v), [true, true, true]);
    assert_eq!(v["contracts"][0]["uses"][0]["line"], 11);
    // Lines added above move the contracts; the inner ones are still found.
    let f = temp("cached.bf", &format!("// a new first line\n\n{src}"));
    let v = prove(&f, &[]);
    assert_eq!(cached(&v), [true, true, true]);
    assert_eq!(v["contracts"][0]["uses"][0]["line"], 13);
    // A changed divmod is proved again, and so is the contract around it.
    let f = temp("cached.bf", &src.replacen("<<<<<<]   // divmod n/10", "<<<<<<]+-   // divmod n/10", 1));
    let v = prove(&f, &[]);
    assert_eq!(cached(&v), [false, true, false], "{v}");
    assert_eq!(cached(&prove(&f, &["--no-cache"])), [false, false, false]);
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
fn suggest_finds_invariants_that_prove() {
    if !have_solver() {
        eprintln!("skipped: z3 is not installed");
        return;
    }
    // multiply.bf without its invariant.
    let src = std::fs::read_to_string("examples/contracts/multiply.bf").unwrap();
    let start = src.find("[{invariant").unwrap() + 1;
    let end = start + src[start..].find('}').unwrap() + 1;
    let bare = format!("{}{}", &src[..start], &src[end..]);
    let f = temp("suggest.bf", &bare);
    let (v, code) = json(&["prove", &f, "--method", "smt"]);
    assert_eq!(code, 6, "it needs an invariant: {v}");
    let (v, code) = json(&["suggest", &f]);
    assert_eq!(code, 0, "{v}");
    let loops = v["loops"].as_array().unwrap();
    assert_eq!(loops.len(), 1, "only the outer loop needs one: {v}");
    assert_eq!(loops[0]["line"], 9);
    assert_eq!(loops[0]["status"], "found");
    let inv = loops[0]["invariant"].as_str().unwrap().to_string();
    // The file is unchanged, and with the invariant pasted in, the contract proves.
    assert_eq!(std::fs::read_to_string(&f).unwrap(), bare);
    let g = temp("suggested.bf", &format!("{}{inv}{}", &bare[..start], &bare[start..]));
    let (v, code) = json(&["prove", &g, "--method", "smt"]);
    assert_eq!(code, 0, "{inv}: {v}");
    // A loop that moves the pointer over a string: where the pointer is, what is
    // already 0 behind it, and how far it has to go.
    let (v, code) = json(&["suggest", "examples/contracts/strings.bf", "--line", "19"]);
    assert_eq!(code, 0, "{v}");
    let inv = v["loops"][0]["invariant"].as_str().unwrap();
    assert!(inv.contains("@S:p-1=0") && inv.contains("decreases old(next0(S))-p"), "{v}");
    // A file whose contracts all prove has nothing to suggest.
    let (v, code) = json(&["suggest", "examples/contracts/max.bf"]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["loops"].as_array().unwrap().len(), 0);
}

#[test]
fn guide_prints_the_handbook_and_its_sections() {
    let o = bfdev(&["guide"]);
    assert_eq!(o.status.code(), Some(0));
    let all = String::from_utf8_lossy(&o.stdout).to_string();
    for topic in ["workflow", "syntax", "assertions", "tests", "debug", "prove", "pitfalls", "example"] {
        let o = bfdev(&["guide", topic]);
        assert_eq!(o.status.code(), Some(0), "{topic}");
        let part = String::from_utf8_lossy(&o.stdout).to_string();
        assert!(part.starts_with("## "), "{topic}: {part}");
        assert!(all.contains(part.trim_end()), "{topic}");
    }
    let o = bfdev(&["guide", "nope"]);
    assert_eq!(o.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&o.stderr).contains("topics: workflow"));
    let (v, code) = json(&["guide", "Prove"]);
    assert_eq!(code, 0);
    assert!(v["text"].as_str().unwrap().contains("bfdev suggest"));
}

#[test]
fn guide_examples_check_and_prove() {
    // Every ```bf block in the guide parses, and its contracts prove.
    let guide = std::fs::read_to_string("src/guide.md").unwrap();
    let blocks: Vec<&str> = guide.split("```bf\n").skip(1).map(|b| b.split("```").next().unwrap()).collect();
    assert!(blocks.len() >= 2);
    for (i, b) in blocks.iter().enumerate() {
        let f = temp(&format!("guide{i}.bf"), b);
        let o = bfdev(&["check", &f]);
        assert_eq!(o.status.code(), Some(0), "block {i}: {}", String::from_utf8_lossy(&o.stdout));
        if b.contains("{requires") && (have_solver() || !b.contains("{invariant")) {
            let o = bfdev(&["prove", &f]);
            assert_eq!(o.status.code(), Some(0), "block {i}: {}", String::from_utf8_lossy(&o.stdout));
        }
    }
}

#[test]
fn plugin_version_matches_the_crate() {
    let plugin: Value = serde_json::from_str(&std::fs::read_to_string(".claude-plugin/plugin.json").unwrap()).unwrap();
    assert_eq!(plugin["version"], env!("CARGO_PKG_VERSION"));
    let skill = std::fs::read_to_string("skills/bfdev/SKILL.md").unwrap();
    assert!(skill.starts_with("---\nname: bfdev\n"));
}
