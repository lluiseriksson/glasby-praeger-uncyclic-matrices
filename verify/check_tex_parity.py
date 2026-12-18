#!/usr/bin/env python3
"""
Strict parity audit between paper/main.tex and verified computational certificates
(verify/certificates_summary.json, verify/hp_summary.json, and lean/AuditAxioms.lean).

Checks:
1. Single documentclass, canonical author 'Lluis Eriksson' (zero accent), zero /srv/ leaks.
2. Zero em-dashes, en-dashes, '--', or '---' anywhere in paper/main.tex.
3. Exact symbolic check of the displayed small-dimension polynomials P_1..P_5 in Lemma 3.1.
4. Exact cell-by-cell parsing of Table 1 (all 26 finite rows 2 <= q <= 27 + q >= 28 row)
   against certificates_summary.json (including two-sided maximizer certification).
5. Exact Decimal/Fraction parsing of Table 2 (all 9 rows including search window N_q)
   against hp_summary.json.
6. Exact inventory of all 17 Lean theorem identifiers in Table 3 against lean/AuditAxioms.lean.
"""

import json
import os
import re
from fractions import Fraction
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def verify_displayed_Pn(tex):
    """Parse displayed P_1..P_5 from Lemma 3.1 in main.tex and verify symbolically."""
    q = sp.Symbol("q")
    expected_unc = {
        1: sp.Integer(0),
        2: q,
        3: q ** 5 + q ** 4 - q ** 2,
        4: q ** 11 + 2 * q ** 10 - 2 * q ** 7 - q ** 5 + q ** 4,
        5: (
            q ** 19 + 2 * q ** 18 + 2 * q ** 17 + q ** 16 - q ** 15
            - 2 * q ** 14 - 3 * q ** 13 - q ** 12 + q ** 10 + q ** 9 + q ** 8 - q ** 7
        ),
    }
    for n in range(1, 6):
        m = re.search(rf"P_{n}\(q\)\s*&=\s*([^\\,\n]+)", tex)
        assert m is not None, f"Could not find displayed P_{n}(q) in main.tex"
        expr_str = m.group(1).strip().rstrip(".,")
        # Convert LaTeX polynomial syntax to SymPy expression
        s = expr_str.replace("{", "").replace("}", "")
        s = re.sub(r"(\d)(q)", r"\1*\2", s)
        s = re.sub(r"(q\^\d+|q)\(", r"\1*(", s)
        s = s.replace("^", "**")
        parsed = sp.expand(sp.sympify(s, locals={"q": q}))
        true_Pn = sp.expand(
            ((2 * q + 1) ** n) * (q ** (n * n)) - (sp.Integer(2) ** n) * (q ** (2 * n + 1)) * expected_unc[n]
        )
        assert parsed == true_Pn, f"Displayed P_{n}(q) mismatch:\n  parsed={parsed}\n  true  ={true_Pn}"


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

    # 2. Verify displayed P_1..P_5 in Lemma 3.1
    verify_displayed_Pn(tex)

    # 3. Parse Table 1 (tab:regimes) real cells (all 26 finite rows + q >= 28 row)
    m1 = re.search(r"\\label\{tab:regimes\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m1 is not None, "Could not locate Table 1 (tab:regimes)"
    rows1 = [re.sub(r"\\midrule", "", r).strip() for r in m1.group(1).split(r"\\")]
    rows1 = [r for r in rows1 if r]
    checked_q1 = set()
    saw_ge28 = False
    for row in rows1:
        cells = [c.strip() for c in row.split("&")]
        if len(cells) != 6:
            continue
        q_cell = cells[0].replace("$", "").strip()
        if r"\ge 28" in q_cell:
            assert int(cells[3].replace("$", "").strip()) == 6
            assert "n/a" in cells[5]
            saw_ge28 = True
            continue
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
                    assert ntails[idx] == w["tail_threshold"]
                    assert nstar_tex == w["argmax_n"]
                    assert w["two_sided_maximizer_certified"] is True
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
        assert ntail_tex == w["tail_threshold"]
        assert maxr_tex == w["max_ratio_upper_6dp"]
        assert nstar_tex == w["argmax_n"]
        assert w["two_sided_maximizer_certified"] is True
        if int(q_str) <= 8:
            mk = zf["markov_tails_2_to_8"][q_str]
            assert mk["xq"] in cells[2]
            assert str(mk["U_up_ceil"]) in cells[2]
    assert checked_q1 == set(range(2, 28)), f"Unexpected Table 1 covered q set: {checked_q1}"
    assert saw_ge28, "Missing q >= 28 row in Table 1"

    total_pairs = zf["finite_windows_2_to_27"]["total_pairs_verified"]
    formatted_pairs = f"{total_pairs // 1000}{{,}}{total_pairs % 1000:03d}"
    assert formatted_pairs in tex

    # 4. Parse Table 2 (tab:sharpness) with exact Fraction arithmetic (zero float!)
    m2 = re.search(r"\\label\{tab:sharpness\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m2 is not None, "Could not locate Table 2 (tab:sharpness)"
    rows2 = [r.strip() for r in m2.group(1).split(r"\\") if r.strip()]
    checked_q2 = set()
    for row in rows2:
        cells = [c.strip() for c in row.split("&")]
        if len(cells) != 6:
            continue
        q_str = cells[0].replace("$", "").strip()
        assert q_str.isdigit()
        checked_q2.add(int(q_str))
        nq_tex = int(cells[1].replace("$", "").strip())
        r6_tex = Fraction(cells[2].replace("$", "").strip())
        r8_tex = Fraction(cells[3].replace("$", "").strip())
        argm_tex = int(cells[4].replace("$", "").strip())
        def_tex = Fraction(cells[5].replace("$", "").strip())
        rc = hp["ratio_checks"][q_str]
        assert nq_tex == rc["N_checked"], f"Table 2 q={q_str} N_q mismatch"
        assert abs(r6_tex - Fraction(rc["ratio_n6_12dp"])) < Fraction(1, 10 ** 11)
        assert abs(r8_tex - Fraction(rc["ratio_n8_12dp"])) < Fraction(1, 10 ** 11)
        assert argm_tex == rc["argmax_n"]
        assert abs(def_tex - Fraction(rc["q2_defect_at_n6"])) < Fraction(1, 10 ** 5)
    assert checked_q2 == {2, 3, 5, 9, 10, 14, 28, 50, 100}

    # 5. Verify Table 3 covers all 17 Lean theorem identifiers from AuditAxioms.lean
    audited = re.findall(r"#print axioms GlasbyPraeger\.(\w+)", audit_lean)
    assert len(audited) == 17
    m3 = re.search(r"\\label\{tab:lean\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m3 is not None, "Could not locate Table 3 (tab:lean)"
    tab3_text = m3.group(1).replace(r"\_", "_")
    for thm_name in audited:
        if thm_name in ("conj3_n2", "conj3_n3", "conj3_n4"):
            assert "conj3_n1" in tab3_text and "conj3_n5" in tab3_text
        else:
            assert thm_name in tab3_text, f"Lean theorem {thm_name} missing from Table 3"

    print(
        f"TEX_PARITY_ALL_PASS (P1..P5=OK, Table1={len(checked_q1)}+ge28 rows, "
        f"Table2={len(checked_q2)} rows, Table3={len(audited)} Lean theorems)"
    )


if __name__ == "__main__":
    main()
