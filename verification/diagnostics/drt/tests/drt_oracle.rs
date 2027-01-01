// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-transport-someip-core` Rust-vs-Lean DRT harness.

use up_transport_someip_diag_drt::{
    DEFAULT_SEED, DrtCase, LIVE_NEGATIVE_CONTROLS, TOTAL_VECTORS, default_oracle_path,
    generate_corpus, run_full_drt, verify_comparator_negative_control,
};

fn has_col(corpus: &[DrtCase], prefix: &str, col: usize, expected: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(col) == Some(expected)
    })
}

fn has_col_prefix(corpus: &[DrtCase], prefix: &str, col: usize, expected_prefix: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.starts_with(expected_prefix))
    })
}

fn has_submode_col(
    corpus: &[DrtCase],
    prefix: &str,
    submode: &str,
    col: usize,
    expected: &str,
) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(2) == Some(submode)
            && c.rust_verdict.split_whitespace().nth(col) == Some(expected)
    })
}

fn has_submode_col_prefix(
    corpus: &[DrtCase],
    prefix: &str,
    submode: &str,
    col: usize,
    expected_prefix: &str,
) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(2) == Some(submode)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.starts_with(expected_prefix))
    })
}

fn has_submode_col_substring(
    corpus: &[DrtCase],
    prefix: &str,
    submode: &str,
    col: usize,
    needle: &str,
) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(2) == Some(submode)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.contains(needle))
    })
}

#[test]
fn drt_corpus_and_comparator_negative_control() -> Result<(), String> {
    let corpus = generate_corpus(DEFAULT_SEED)?;
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "expected {TOTAL_VECTORS} DRT vectors, got {}",
            corpus.len()
        ));
    }

    // Exact column-level non-degeneracy checks across all 6 categories.
    let col_checks: &[(&str, &str, usize, &str)] = &[
        // ids: col 2=src_ok, 3=wire_ok, 7=img_new, 8=mt, 10=session
        ("ids src_ok=1", "ids ", 2, "1"),
        ("ids src_ok=0", "ids ", 2, "0"),
        ("ids wire_ok=1", "ids ", 3, "1"),
        ("ids wire_ok=0", "ids ", 3, "0"),
        ("ids img_new na", "ids ", 7, "na"),
        ("ids mt none", "ids ", 8, "none"),
        ("ids mt req", "ids ", 8, "ok:req:0"),
        ("ids mt req_nr", "ids ", 8, "ok:req_nr:1"),
        ("ids mt notif", "ids ", 8, "ok:notif:2"),
        ("ids mt resp", "ids ", 8, "ok:resp:128"),
        ("ids mt err", "ids ", 8, "ok:err:129"),
        ("ids mt tp_req", "ids ", 8, "ok:tp_req:32"),
        ("ids mt tp_req_nr", "ids ", 8, "ok:tp_req_nr:33"),
        ("ids mt tp_notif", "ids ", 8, "ok:tp_notif:34"),
        ("ids mt tp_resp", "ids ", 8, "ok:tp_resp:160"),
        ("ids mt tp_err", "ids ", 8, "ok:tp_err:161"),
        ("ids session zero", "ids ", 10, "zero"),
        // mapping: col 2=dep/setup/uuri, 3=fwd, 4=inv
        ("mapping dep skip", "mapping ", 2, "skip"),
        (
            "mapping dep non_concrete",
            "mapping ",
            2,
            "dep_err:non_concrete:3",
        ),
        (
            "mapping dep invalid_res",
            "mapping ",
            2,
            "dep_err:invalid_res:0:3",
        ),
        ("mapping uuri_err", "mapping ", 2, "uuri_err:3"),
        (
            "mapping fwd non_concrete",
            "mapping ",
            3,
            "fwd_err:non_concrete:3",
        ),
        (
            "mapping fwd invalid_res",
            "mapping ",
            3,
            "fwd_err:invalid_res:0:3",
        ),
        (
            "mapping inv invalid_auth",
            "mapping ",
            4,
            "inv_err:invalid_auth:3",
        ),
        ("mapping inv inv_auth_err", "mapping ", 4, "inv_auth_err:3"),
    ];
    for &(label, prefix, col, expected) in col_checks {
        if !has_col(&corpus, prefix, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] == {expected})"
            ));
        }
    }

    let prefix_checks: &[(&str, &str, usize, &str)] = &[
        // ids
        ("ids rk_method ok", "ids ", 5, "ok:"),
        ("ids rk_method err:service", "ids ", 5, "err:service:"),
        ("ids rk_method err:major", "ids ", 5, "err:major:"),
        ("ids rk_method err:method", "ids ", 5, "err:method:"),
        ("ids rk_event ok", "ids ", 6, "ok:"),
        ("ids rk_event err:service", "ids ", 6, "err:service:"),
        ("ids rk_event err:major", "ids ", 6, "err:major:"),
        ("ids rk_event err:event", "ids ", 6, "err:event:"),
        ("ids img_new ok", "ids ", 7, "ok:"),
        ("ids img_new err:service", "ids ", 7, "err:service:"),
        ("ids img_new err:method", "ids ", 7, "err:method:"),
        ("ids img_new err:event", "ids ", 7, "err:event:"),
        ("ids rc std", "ids ", 9, "std:"),
        ("ids rc other", "ids ", 9, "other:"),
        ("ids session nonzero", "ids ", 10, "nonzero:"),
        // mapping
        (
            "mapping setup_err dup_field",
            "mapping ",
            2,
            "setup_err:dup_field:",
        ),
        ("mapping dep_ok", "mapping ", 2, "dep_ok:"),
        (
            "mapping dep_err tbl_conflict",
            "mapping ",
            2,
            "dep_err:tbl_conflict:",
        ),
        ("mapping dep_err tbl_cap", "mapping ", 2, "dep_err:tbl_cap:"),
        ("mapping fwd_ok", "mapping ", 3, "fwd_ok:"),
        ("mapping fwd_err no_wire", "mapping ", 3, "fwd_err:no_wire:"),
        (
            "mapping fwd_err unmapped_src",
            "mapping ",
            3,
            "fwd_err:unmapped_src:",
        ),
        ("mapping inv_ok", "mapping ", 4, "inv_ok:"),
        (
            "mapping inv_err unmapped_wire",
            "mapping ",
            4,
            "inv_err:unmapped_wire:",
        ),
        // header_decode: col 2
        ("header_decode ok", "header_decode ", 2, "ok:"),
        ("header_decode err:short", "header_decode ", 2, "err:short:"),
        (
            "header_decode err:min_len",
            "header_decode ",
            2,
            "err:min_len:",
        ),
        (
            "header_decode err:len_mismatch",
            "header_decode ",
            2,
            "err:len_mismatch:",
        ),
        (
            "header_decode err:bad_proto",
            "header_decode ",
            2,
            "err:bad_proto:",
        ),
        (
            "header_decode err:bad_major",
            "header_decode ",
            2,
            "err:bad_major:",
        ),
        (
            "header_decode err:bad_type",
            "header_decode ",
            2,
            "err:bad_type:",
        ),
    ];
    for &(label, prefix, col, expected_prefix) in prefix_checks {
        if !has_col_prefix(&corpus, prefix, col, expected_prefix) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] starts with {expected_prefix})"
            ));
        }
    }

    let submode_exact: &[(&str, &str, &str, usize, &str)] = &[
        // table faults: col 3=written, 4=total, 5=csv
        ("table faults empty", "table ", "faults", 4, "0"),
        ("table faults zero written", "table ", "faults", 3, "0"),
        // header_build req/evt/ans/len
        (
            "header_build req route_kind",
            "header_build ",
            "req",
            3,
            "err:route_kind:method:event:3",
        ),
        (
            "header_build req zero_req_sess",
            "header_build ",
            "req",
            3,
            "err:zero_req_sess:3",
        ),
        (
            "header_build evt route_kind",
            "header_build ",
            "evt",
            3,
            "err:route_kind:event:method:3",
        ),
        (
            "header_build ans zero_err_code",
            "header_build ",
            "ans",
            3,
            "err:zero_err_code:3",
        ),
        (
            "header_build len overflow",
            "header_build ",
            "len",
            3,
            "err:overflow:11",
        ),
        // cookie raw & hdr
        ("cookie raw ok:1", "cookie ", "raw", 3, "ok:1"),
        ("cookie raw ok:0", "cookie ", "raw", 3, "ok:0"),
        ("cookie hdr ok:1", "cookie ", "hdr", 3, "ok:1"),
        ("cookie hdr ok:0", "cookie ", "hdr", 3, "ok:0"),
    ];
    for &(label, prefix, submode, col, expected) in submode_exact {
        if !has_submode_col(&corpus, prefix, submode, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} {submode} col[{col}] == {expected})"
            ));
        }
    }

    let submode_prefixes: &[(&str, &str, &str, usize, &str)] = &[
        // table build
        ("table build ok", "table ", "build", 3, "ok:"),
        ("table build err:cap", "table ", "build", 3, "err:cap:"),
        (
            "table build err:conflict",
            "table ",
            "build",
            3,
            "err:conflict:",
        ),
        ("table build dep_ok", "table ", "build", 6, "dep_ok:"),
        (
            "table build dep_err:cap",
            "table ",
            "build",
            6,
            "dep_err:cap:",
        ),
        (
            "table build dep_err:conflict",
            "table ",
            "build",
            6,
            "dep_err:conflict:",
        ),
        // header_build
        ("header_build req ok", "header_build ", "req", 3, "ok:"),
        (
            "header_build req enc_ok",
            "header_build ",
            "req",
            4,
            "enc_ok:",
        ),
        (
            "header_build req enc_err:out_small",
            "header_build ",
            "req",
            4,
            "enc_err:out_small:",
        ),
        (
            "header_build req enc_err:len_mismatch",
            "header_build ",
            "req",
            4,
            "enc_err:len_mismatch:",
        ),
        ("header_build evt ok", "header_build ", "evt", 3, "ok:"),
        (
            "header_build evt enc_ok",
            "header_build ",
            "evt",
            4,
            "enc_ok:",
        ),
        (
            "header_build evt enc_err:out_small",
            "header_build ",
            "evt",
            4,
            "enc_err:out_small:",
        ),
        ("header_build ans ok", "header_build ", "ans", 3, "ok:"),
        (
            "header_build ans bad_ans_type",
            "header_build ",
            "ans",
            3,
            "err:bad_ans_type:",
        ),
        (
            "header_build ans enc_ok",
            "header_build ",
            "ans",
            4,
            "enc_ok:",
        ),
        ("header_build len ok", "header_build ", "len", 3, "ok:"),
        // cookie raw decode_err
        ("cookie raw decode_err", "cookie ", "raw", 3, "decode_err:"),
    ];
    for &(label, prefix, submode, col, expected_prefix) in submode_prefixes {
        if !has_submode_col_prefix(&corpus, prefix, submode, col, expected_prefix) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} {submode} col[{col}] starts with {expected_prefix})"
            ));
        }
    }

    let submode_substrs: &[(&str, &str, &str, usize, &str)] = &[
        ("table faults range witness", "table ", "faults", 5, ":none"),
        (
            "table faults collision witness",
            "table ",
            "faults",
            5,
            ":some:",
        ),
    ];
    for &(label, prefix, submode, col, needle) in submode_substrs {
        if !has_submode_col_substring(&corpus, prefix, submode, col, needle) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} {submode} col[{col}] contains {needle})"
            ));
        }
    }

    verify_comparator_negative_control(&corpus)?;
    Ok(())
}

#[test]
#[ignore = "needs Lean oracle"]
fn drt_live_rust_vs_lean_oracle() -> Result<(), String> {
    let oracle = default_oracle_path();
    let required = std::env::var("UP_TRANSPORT_SOMEIP_DRT_REQUIRE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    if !oracle.is_file() {
        if required {
            return Err(format!(
                "UP_TRANSPORT_SOMEIP_DRT_REQUIRE=1 but Lean oracle binary is missing at {}",
                oracle.display()
            ));
        }
        return Err(format!(
            "Lean oracle binary is missing at {} (build proofs/ up-transport-someip-drt or set UP_TRANSPORT_SOMEIP_DRT_BIN)",
            oracle.display()
        ));
    }

    let (report, live_neg) = run_full_drt(&oracle, DEFAULT_SEED)?;
    if report.matched != TOTAL_VECTORS
        || !report.divergences.is_empty()
        || live_neg != LIVE_NEGATIVE_CONTROLS
    {
        return Err(format!(
            "unexpected DRT summary: matched={}/{}, divergences={}, live_neg={live_neg}",
            report.matched,
            report.total,
            report.divergences.len()
        ));
    }
    Ok(())
}
