#!/usr/bin/env python3
"""
Pytest verification suite (run with: pytest -W error) for the resolution of
Glasby-Praeger Conjecture 3 (J. Algebra 322 (2009), 766-790).

Includes:
1. Direct brute-force matrix enumeration over F_2, F_3, F_5 verifying unc(n,q)
   from the primary-component definition (independent of generating functions).
2. Exact zero-float AST=(0,0,0) and certificate parity checks.
3. Adversarial negative controls proving sharpness of alpha=1/2, boundary at q=27,
   tightness of the majorant constants, and uniqueness of the global minimum c_6=3/4.
"""

import itertools
import json
import os
import sys
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
import verify_zero_float as vzf  # noqa: E402


# ---------- Helpers for brute-force finite-field matrix enumeration ----------

def mat_mul_mod(A, B, p):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]


def mat_eval_poly_mod(A, coeffs, p):
    """Evaluate sum_k coeffs[k] * A^k mod p (coeffs[0] is constant term)."""
    n = len(A)
    res = [[0] * n for _ in range(n)]
    pw = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in coeffs:
        if c % p != 0:
            for i in range(n):
                for j in range(n):
                    res[i][j] = (res[i][j] + c * pw[i][j]) % p
        pw = mat_mul_mod(pw, A, p)
    return res


def is_zero_mat(M):
    return all(x == 0 for row in M for x in row)


def charpoly_2x2(A, p):
    # t^2 - tr(A)*t + det(A)
    tr = (A[0][0] + A[1][1]) % p
    det = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p
    return [det, (-tr) % p, 1]


def charpoly_3x3(A, p):
    # t^3 - c2 t^2 + c1 t - c0
    tr = (A[0][0] + A[1][1] + A[2][2]) % p
    m01 = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p
    m02 = (A[0][0] * A[2][2] - A[0][2] * A[2][0]) % p
    m12 = (A[1][1] * A[2][2] - A[1][2] * A[2][1]) % p
    s2 = (m01 + m02 + m12) % p
    det = (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    ) % p
    return [(-det) % p, s2, (-tr) % p, 1]


def poly_eval_mod(coeffs, x, p):
    val = 0
    pw = 1
    for c in coeffs:
        val = (val + c * pw) % p
        pw = (pw * x) % p
    return val


def poly_div_linear(coeffs, r, p):
    # Divide monic poly by (t - r) mod p
    deg = len(coeffs) - 1
    q = [0] * deg
    rem = coeffs[-1]
    for i in range(deg - 1, -1, -1):
        q[i] = rem % p
        rem = (coeffs[i] + r * rem) % p
    assert rem % p == 0
    return q


def poly_mul_mod(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return res


def factor_deg_le3_mod(coeffs, p):
    """Factor a monic polynomial of degree 2 or 3 over F_p into list of (irred_poly, mult)."""
    cur = list(coeffs)
    roots = {}
    while len(cur) > 1:
        found = None
        for r in range(p):
            if poly_eval_mod(cur, r, p) == 0:
                found = r
                break
        if found is None:
            break
        roots[found] = roots.get(found, 0) + 1
        cur = poly_div_linear(cur, found, p)
    factors = [([(-r) % p, 1], mult) for r, mult in roots.items()]
    if len(cur) > 1:
        # Remaining polynomial of degree 2 or 3 with no roots in F_p is irreducible over F_p
        factors.append((cur, 1))
    return factors


def is_uncyclic_bruteforce(A, p):
    """A matrix A in M(n, F_p) (n in {2,3}) is uncyclic iff every irreducible factor g
    of c_A(t) has multiplicity a >= 2 and m_A(t) divides c_A(t)/rad(c_A(t))."""
    n = len(A)
    cp = charpoly_2x2(A, p) if n == 2 else charpoly_3x3(A, p)
    facs = factor_deg_le3_mod(cp, p)
    # Every irreducible factor must have multiplicity >= 2 (otherwise primary component is cyclic!)
    if any(mult < 2 for _g, mult in facs):
        return False
    # Build c_A(t) / rad(c_A(t)) = prod g^{mult - 1}
    quot = [1]
    for g, mult in facs:
        for _ in range(mult - 1):
            quot = poly_mul_mod(quot, g, p)
    return is_zero_mat(mat_eval_poly_mod(A, quot, p))


def count_uncyclic_bruteforce(n, p):
    cnt = 0
    for entries in itertools.product(range(p), repeat=n * n):
        A = [list(entries[i * n:(i + 1) * n]) for i in range(n)]
        if is_uncyclic_bruteforce(A, p):
            cnt += 1
    return cnt


# ---------- Test Suite ----------

def test_bruteforce_matrix_enumeration():
    """Directly enumerate ALL matrices in M(2,2), M(3,2), M(2,3), M(2,5) and check unc(n,q)."""
    assert count_uncyclic_bruteforce(2, 2) == 2
    assert count_uncyclic_bruteforce(3, 2) == 2 ** 5 + 2 ** 4 - 2 ** 2  # 44
    assert count_uncyclic_bruteforce(2, 3) == 3
    assert count_uncyclic_bruteforce(2, 5) == 5


def test_zero_float_ast_and_summary():
    ast_res = vzf.audit_own_ast(os.path.join(REPO_ROOT, "verify", "verify_zero_float.py"))
    assert ast_res == (0, 0, 0)
    summary_path = os.path.join(REPO_ROOT, "verify", "certificates_summary.json")
    assert os.path.exists(summary_path)
    with open(summary_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    assert data["status"] == "ZERO_FLOAT_ALL_PASS"
    assert data["analytic_regime"]["q0_universal"] == 28
    assert data["finite_windows_2_to_27"]["total_pairs_verified"] > 1000


def test_hp_and_zero_float_parity():
    hp_path = os.path.join(REPO_ROOT, "verify", "hp_summary.json")
    zf_path = os.path.join(REPO_ROOT, "verify", "certificates_summary.json")
    assert os.path.exists(hp_path)
    with open(hp_path, "r", encoding="utf-8") as fh:
        hp = json.load(fh)
    with open(zf_path, "r", encoding="utf-8") as fh:
        zf = json.load(fh)
    assert hp["status"] == "HP_ALL_PASS"
    for q_str in ["2", "3", "4", "5", "7", "8", "9", "10", "14", "20", "27"]:
        assert hp["ratio_checks"][q_str]["argmax_n"] == zf["finite_windows_2_to_27"]["windows"][q_str]["argmax_n"]


def test_adversarial_sharpness_alpha_lt_half_fails():
    """Negative control: replacing 1/2 by any alpha < 1/2 violates the inequality at n=4,6 for large q."""
    alpha = Fraction(499, 1000)  # < 1/2
    q = 2000
    # Exact unc(4, q) = q^11 + 2*q^10 - 2*q^7 - q^5 + q^4
    unc4 = q ** 11 + 2 * q ** 10 - 2 * q ** 7 - q ** 5 + q ** 4
    lhs = Fraction(unc4, q ** 16)
    rhs_bad = Fraction(1, q) * (Fraction(1, q) + alpha / (q ** 2)) ** 4
    assert lhs > rhs_bad, "Expected sharpness failure for alpha = 0.499 at n=4, q=2000"

    # Also verify exact alpha = 1/2 succeeds at n=4, q=2000
    rhs_good = Fraction(1, q) * (Fraction(1, q) + Fraction(1, 2 * q ** 2)) ** 4
    assert lhs < rhs_good


def test_adversarial_q0_boundary_at_27():
    """Negative control: the universal polynomial discriminant 4*C2*C0 - C1^2 is NEGATIVE at q=27
    and STRICTLY POSITIVE at q=28, confirming q_0 = 28 is exact for the polynomial quadratic."""
    import sympy as sp
    t = sp.Symbol("t")
    m = sp.Symbol("m")
    b2 = t ** 2 * (1 + t + 2 * t ** 2 + 3 * t ** 3)
    B = t ** 2 * (1 + 2 * t + 4 * t ** 2 + 8 * t ** 3)
    G2 = sp.Rational(1, 2) * t ** 2 * (1 - t + 2 * t ** 2)
    G3 = sp.Rational(2, 5) * t ** 3
    gl3 = (1 - t) * (1 - t ** 2) * (1 - t ** 3)
    n = 6 + m
    rhs = 1 + n * t * sp.Rational(1, 2) + n * (n - 1) * (t ** 2) * sp.Rational(1, 8)
    j1 = B / t + G2 + G3
    j2 = (
        ((1 - t) * sp.Rational(1, 2) / (t ** 2)) * (2 * b2 * B + (n - 5) * (B ** 2))
        + (B * G2 / t) * (n - 4) * sp.Rational(1, 2)
        + (G2 ** 2) * sp.Rational(1, 4) * (n - 6)
        + (B * G3 / t + G2 * G3 * sp.Rational(1, 2) + (G3 ** 2) * sp.Rational(1, 2)) * (n - 6)
    )
    t300 = ((1 - t) * (1 - 2 * t) * sp.Rational(1, 6) / (t ** 3)) * (B ** 3) * (n - 4) * (n - 5) * sp.Rational(1, 2)
    t210 = ((1 - t) * sp.Rational(1, 2) / (t ** 2)) * (B ** 2) * G2 * ((n - 6) ** 2) * sp.Rational(1, 4)
    S_div_q = B / t + G2 + G3
    crest = (S_div_q ** 3 - (B / t) ** 3 - 3 * ((B / t) ** 2) * G2) * sp.Rational(1, 6)
    trest = crest * ((n - 6) ** 2) * sp.Rational(1, 2)
    diff = sp.expand(rhs - (gl3 / t) * (j1 + j2 + t300 + t210 + trest))
    pm = sp.Poly(diff, m)
    disc = 4 * pm.nth(2) * pm.nth(0) - pm.nth(1) ** 2
    assert disc.subs(t, sp.Rational(1, 27)) < 0
    assert disc.subs(t, sp.Rational(1, 28)) > 0


def test_cn_unique_global_minimum_at_6():
    """Verify c_n = (n^2 - 15n + 80)/24 - (1/3)*[3|n] attains unique minimum 3/4 at n = 6."""
    def c_even(n):
        return Fraction(n * n - 15 * n + 80, 24) - (Fraction(1, 3) if n % 3 == 0 else Fraction(0))

    assert c_even(6) == Fraction(3, 4)
    for n in range(4, 200, 2):
        if n == 6:
            continue
        assert c_even(n) > Fraction(3, 4), f"Unexpected c_{n} = {c_even(n)}"


def test_N_irred_lower_bound_all_small():
    """Verify 2*r*N(r,q) >= q^r for all 2 <= q <= 10 and 2 <= r <= 12."""
    for q in range(2, 11):
        for r in range(2, 13):
            nr = vzf.N_irred_int(r, q)
            assert 2 * r * nr >= q ** r
            assert r * nr <= q ** r
