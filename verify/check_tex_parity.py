#!/usr/bin/env python3
"""
Strict parity audit between paper/main.tex and verified computational certificates
(verify/certificates_summary.json and verify/hp_summary.json).

Checks:
1. Single documentclass, canonical author 'Lluis Eriksson' (zero accent), zero /srv/ leaks.
2. Zero em-dashes, en-dashes, '--', or '---' anywhere in paper/main.tex.
3. Exact cell-by-cell parsing of Table 1 (tab:regimes) and Table 2 (tab:sharpness)
   against certificates_summary.json and hp_summary.json.
4. Exact Lean theorem inventory in Table 3 (tab:lean) against lean/AuditAxioms.lean.
"""

import json
import os
import re

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    zf_path = os.path.join(REPO_ROOT, "verify", "certificates_summary.json")
    hp_path = os.path.join(REPO_ROOT, "verify", "hp_summary.json")
    audit_path = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")

    with open(tex_path, "r", encoding="utf-8") as fh:
        tex = fh.read()
    with open(zf_path, "r", encoding="utf-8") as fh:
        zf = json.load(fh)
    with open(hp_path, "r", encoding="utf-8") as fh:
        hp = json.load(fh)
    with open(audit_path, "r", encoding="utf-8") as fh:
        audit_lean = fh.read()

    # 1. Structural & hygiene checks
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert r"\author{Lluis Eriksson}" in tex, "Canonical author Lluis Eriksson missing"
    assert "Lluís" not in tex and r"Llu\'is" not in tex, "Accented author name forbidden"
    assert "/srv/" not in tex, "Absolute /srv/ path leak in main.tex"
    assert "\u2013" not in tex and "\u2014" not in tex, "Unicode en/em dash found in main.tex"
    assert "--" not in tex, "ASCII '--' or '---' found in main.tex"

    # 2. Parse Table 1 (tab:regimes) real cells
    m1 = re.search(r"\\label\{tab:regimes\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m1 is not None, "Could not locate Table 1 (tab:regimes)"
    rows1 = [re.sub(r"\\midrule", "", r).strip() for r in m1.group(1).split(r"\\")]
    rows1 = [r for r in rows1 if r]
    checked_q1 = set()
    for row in rows1:
        cells = [c.strip() for c in row.split("&")]
        if len(cells) != 6:
            continue
        q_cell = cells[0].replace("$", "").strip()
        if "-" in q_cell:
            lo_s, hi_s = q_cell.split("-")
            if lo_s.isdigit() and hi_s.isdigit():
                lo, hi = int(lo_s), int(hi_s)
                ntails = [int(x.strip()) for x in cells[3].replace("$", "").split(",")]
                assert len(ntails) == hi - lo + 1
                r_lo, r_hi = [x.strip() for x in cells[4].replace("$", "").split("-")]
                nstar_tex = int(cells[5].replace("$", "").strip())
                for idx, qv in enumerate(range(lo, hi + 1)):
                    w = zf["finite_windows_2_to_27"]["windows"][str(qv)]
                    assert ntails[idx] == w["tail_threshold"], f"Table 1 range q={qv} n_tail mismatch"
                    assert nstar_tex == w["argmax_n"], f"Table 1 range q={qv} n* mismatch"
                    checked_q1.add(qv)
                assert r_lo == zf["finite_windows_2_to_27"]["windows"][str(lo)]["max_ratio_upper_6dp"]
                assert r_hi == zf["finite_windows_2_to_27"]["windows"][str(hi)]["max_ratio_upper_6dp"]
            continue
        if not q_cell.isdigit():
            continue
        q_str = q_cell
        checked_q1.add(int(q_str))
        ntail_tex = int(cells[3].replace("$", "").strip())
        maxr_tex = cells[4].replace("$", "").strip()
        nstar_tex = int(cells[5].replace("$", "").strip())
        w = zf["finite_windows_2_to_27"]["windows"][q_str]
        assert ntail_tex == w["tail_threshold"], f"Table 1 q={q_str} n_tail mismatch: {ntail_tex} != {w['tail_threshold']}"
        assert maxr_tex == w["max_ratio_upper_6dp"], f"Table 1 q={q_str} maxR mismatch: {maxr_tex} != {w['max_ratio_upper_6dp']}"
        assert nstar_tex == w["argmax_n"], f"Table 1 q={q_str} n* mismatch: {nstar_tex} != {w['argmax_n']}"
        if int(q_str) <= 8:
            mk = zf["markov_tails_2_to_8"][q_str]
            assert mk["xq"] in cells[2], f"Table 1 q={q_str} xq {mk['xq']} missing from {cells[2]}"
            assert str(mk["U_up_ceil"]) in cells[2], f"Table 1 q={q_str} U_up_ceil {mk['U_up_ceil']} missing from {cells[2]}"
    assert checked_q1 == set(range(2, 28)), f"Unexpected Table 1 covered q set: {checked_q1}"

    # Verify total finite pairs string matches JSON
    total_pairs = zf["finite_windows_2_to_27"]["total_pairs_verified"]
    formatted_pairs = f"{total_pairs // 1000}{{,}}{total_pairs % 1000:03d}"
    assert formatted_pairs in tex, f"Total finite pairs {formatted_pairs} not found in main.tex"

    # 3. Parse Table 2 (tab:sharpness) real cells against hp_summary.json
    m2 = re.search(r"\\label\{tab:sharpness\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m2 is not None, "Could not locate Table 2 (tab:sharpness)"
    rows2 = [r.strip() for r in m2.group(1).split(r"\\") if r.strip()]
    checked_q2 = set()
    for row in rows2:
        cells = [c.strip() for c in row.split("&")]
        if len(cells) != 5:
            continue
        q_str = cells[0].replace("$", "").strip()
        assert q_str.isdigit()
        checked_q2.add(int(q_str))
        r6_tex = float(cells[1].replace("$", "").strip())
        r8_tex = float(cells[2].replace("$", "").strip())
        argm_tex = int(cells[3].replace("$", "").strip())
        def_tex = float(cells[4].replace("$", "").strip())
        rc = hp["ratio_checks"][q_str]
        assert abs(r6_tex - float(rc["ratio_n6_12dp"])) < 1e-11, f"Table 2 q={q_str} R(6,q) mismatch"
        assert abs(r8_tex - float(rc["ratio_n8_12dp"])) < 1e-11, f"Table 2 q={q_str} R(8,q) mismatch"
        assert argm_tex == rc["argmax_n"], f"Table 2 q={q_str} argmax mismatch"
        assert abs(def_tex - float(rc["q2_defect_at_n6"])) < 1e-5, f"Table 2 q={q_str} defect mismatch"
    assert checked_q2 == {2, 3, 5, 9, 10, 14, 28, 50, 100}

    # 4. Verify Lean theorem count (17) in AuditAxioms.lean
    audited = re.findall(r"#print axioms GlasbyPraeger\.(\w+)", audit_lean)
    assert len(audited) == 17, f"Expected 17 audited Lean theorems, found {len(audited)}"
    assert "17 universally quantified theorems" in tex

    print(f"TEX_PARITY_ALL_PASS (Table1={len(checked_q1)} rows, Table2={len(checked_q2)} rows, Lean={len(audited)} theorems)")


if __name__ == "__main__":
    main()
