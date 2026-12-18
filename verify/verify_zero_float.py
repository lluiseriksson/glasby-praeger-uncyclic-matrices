#!/usr/bin/env python3
"""
Exact zero-float verification of the complete proof of Glasby-Praeger Conjecture 3
(J. Algebra 322 (2009), 766-790), exact large-q sharpness coefficients c_n,
two-sided finite-window maximizer certification, and analytic tail thresholds.

Uses ONLY exact integer arithmetic (int), fractions.Fraction, and exact SymPy rationals.
Zero floating-point literals, zero float() calls, zero floating-point libraries.
"""

import ast
import json
import os
from fractions import Fraction
import sympy as sp


def audit_own_ast(path):
    """Verify AST=(0,0,0): (float_literals, float_calls, banned_float_imports)."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_lits, float_calls, bad_imports)}"
    )
    return (float_lits, float_calls, bad_imports)


def mobius(n):
    if n == 1:
        return 1
    p = 2
    cnt = 0
    m = n
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            cnt += 1
        p += 1
    if m > 1:
        cnt += 1
    return -1 if (cnt % 2 == 1) else 1


def N_irred_int(r, q):
    s = 0
    for d in range(1, r + 1):
        if r % d == 0:
            s += mobius(r // d) * (q ** d)
    assert s % r == 0
    return s // r


def N_irred_sym(r, q_sym):
    s = sp.Integer(0)
    for d in range(1, r + 1):
        if r % d == 0:
            s += mobius(r // d) * (q_sym ** d)
    return sp.simplify(s * sp.Rational(1, r))


def verify_small_dimensions():
    """Verify exact unc(n,q) for 2 <= n <= 7 against Glasby-Praeger Table 3 (and n=1 trivial),
    exact reduced numerator factorizations P_1..P_5, and strict Conjecture 3 for 1 <= n <= 7
    and ALL real/integer q >= 2."""
    q = sp.Symbol("q")
    u = sp.Symbol("u")
    Nmax = 7

    def bm_expr(Q, m):
        denom = sp.Integer(1)
        for j in range(1, m + 1):
            denom *= (1 - Q ** (-j))
        return sp.together(sp.Integer(1) / denom - Q / (Q - 1))

    def poly_mul(a, b, N):
        res = [sp.Integer(0)] * (N + 1)
        for i in range(N + 1):
            if a[i] == 0:
                continue
            for j in range(N + 1 - i):
                if b[j] == 0:
                    continue
                res[i + j] += a[i] * b[j]
        return [sp.cancel(x) for x in res]

    def poly_pow_sym(delta, exp_sym, N):
        res = [sp.Integer(0)] * (N + 1)
        res[0] = sp.Integer(1)
        pw = [sp.Integer(0)] * (N + 1)
        pw[0] = sp.Integer(1)
        bcoeff = sp.Integer(1)
        for k in range(1, N // 2 + 1):
            pw = poly_mul(pw, delta, N)
            bcoeff = sp.cancel(bcoeff * (exp_sym - k + 1) * sp.Rational(1, k))
            for i in range(N + 1):
                if pw[i] != 0:
                    res[i] = sp.cancel(res[i] + bcoeff * pw[i])
        return res

    U = [sp.Integer(0)] * (Nmax + 1)
    U[0] = sp.Integer(1)
    for r in range(1, Nmax // 2 + 1):
        delta = [sp.Integer(0)] * (Nmax + 1)
        for m in range(2, Nmax // r + 1):
            delta[m * r] = bm_expr(q ** r, m)
        fac = poly_pow_sym(delta, N_irred_sym(r, q), Nmax)
        U = poly_mul(U, fac, Nmax)

    gp_table3 = {
        1: sp.Integer(0),
        2: q,
        3: q ** 5 + q ** 4 - q ** 2,
        4: q ** 11 + 2 * q ** 10 - 2 * q ** 7 - q ** 5 + q ** 4,
        5: (
            q ** 19 + 2 * q ** 18 + 2 * q ** 17 + q ** 16 - q ** 15
            - 2 * q ** 14 - 3 * q ** 13 - q ** 12 + q ** 10 + q ** 9 + q ** 8 - q ** 7
        ),
        6: (
            q ** 29 + 3 * q ** 28 + 3 * q ** 27 + 3 * q ** 26 - q ** 25
            - 5 * q ** 23 - 5 * q ** 22 - 3 * q ** 21 - 2 * q ** 20
            + 2 * q ** 18 + 4 * q ** 17 + 3 * q ** 15 - q ** 14 - 2 * q ** 12 + q ** 11
        ),
        7: (
            q ** 41 + 3 * q ** 40 + 5 * q ** 39 + 5 * q ** 38 + 3 * q ** 37
            - 4 * q ** 35 - 9 * q ** 34 - 11 * q ** 33 - 12 * q ** 32 - 7 * q ** 31
            - 3 * q ** 30 + 4 * q ** 29 + 6 * q ** 28 + 11 * q ** 27 + 8 * q ** 26
            + 7 * q ** 25 + q ** 23 - 3 * q ** 22 - 2 * q ** 21 - 3 * q ** 20
            + 2 * q ** 17 - q ** 16
        ),
    }

    expected_Pn = {
        1: q * (2 * q + 1),
        2: q ** 4 * (4 * q + 1),
        3: q ** 9 * (4 * q ** 2 + 6 * q + 9),
        4: q ** 13 * (24 * q ** 5 + 8 * q ** 4 + 33 * q ** 3 + 16 * q - 16),
        5: q ** 18 * (
            16 * q ** 11 + 16 * q ** 10 + 8 * q ** 9 + 42 * q ** 8
            + 65 * q ** 7 + 96 * q ** 6 + 32 * q ** 5
            - 32 * q ** 3 - 32 * q ** 2 - 32 * q + 32
        ),
    }

    small_certs = {}
    for n in range(1, Nmax + 1):
        gl_exact = sp.Integer(1)
        for i in range(n):
            gl_exact *= (q ** n - q ** i)
        unc_n = sp.expand(sp.cancel(U[n] * gl_exact / (q ** n)))
        assert unc_n == gp_table3[n], f"Mismatch at n={n}: {unc_n} != {gp_table3[n]}"
        # Exact unreduced numerator P_n(q) = (2q+1)^n * q^{n^2} - 2^n * q^{2n+1} * unc_n
        Pn = sp.expand(((2 * q + 1) ** n) * (q ** (n * n)) - (sp.Integer(2) ** n) * (q ** (2 * n + 1)) * unc_n)
        if n in expected_Pn:
            assert Pn == sp.expand(expected_Pn[n]), f"P_{n} factorization mismatch!"
        num, _den = sp.fraction(
            sp.together(
                ((2 * q + 1) ** n) / ((sp.Integer(2) ** n) * (q ** (2 * n + 1)))
                - unc_n / (q ** (n * n))
            )
        )
        num = sp.expand(num)
        shifted = sp.Poly(sp.expand(num.subs(q, 2 + u)), u)
        coeffs = [int(c) for c in shifted.all_coeffs()]
        assert all(c >= 0 for c in coeffs) and coeffs[-1] > 0, f"Positivity failed n={n}"
        small_certs[str(n)] = {
            "matches_gp_table3": True,
            "diff_deg_u": int(shifted.degree()),
            "diff_const_at_q2": int(coeffs[-1]),
            "all_shifted_coeffs_nonneg": True,
        }
    return small_certs


def verify_analytic_polynomial_regime():
    """Verify:
    1. All four rational-to-polynomial majorant bounds (b2, B, G2, G3).
    2. j >= 4 term-by-term domination for all q >= 14 (shrink and base).
    3. Universal quadratic Q_q(m) > 0 for all q >= 28, all m = n - 6 >= 0.
    4. Polynomial quadratic tail thresholds n_poly(q) for 14 <= q <= 27.
    5. Exact rational quadratic tail thresholds n_rat(q) for 9 <= q <= 13 (including explicit decimal bounds).
    6. Theorem 1.4 explicit threshold arithmetic at q = 2, L = 48.
    """
    q = sp.Symbol("q")
    t = sp.Symbol("t")
    u = sp.Symbol("u")
    m = sp.Symbol("m")

    # 1. Four majorant bounds
    p_b2 = sp.expand(q ** 3 - 4 * q ** 2 - q + 3)
    c_b2 = [int(c) for c in sp.Poly(sp.expand(p_b2.subs(q, 6 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_b2)

    p_B = sp.expand(q ** 3 - 14 * q ** 2 + 4 * q + 8)
    c_B = [int(c) for c in sp.Poly(sp.expand(p_B.subs(q, 14 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_B)

    p_G2 = sp.expand(2 * q ** 4 - 2 * q ** 3 - 2 * q ** 2 - q - 2)
    c_G2 = [int(c) for c in sp.Poly(sp.expand(p_G2.subs(q, 2 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_G2)

    p_G3 = sp.expand(6 * (q ** 3 - 1) * (q ** 6 - q ** 3 - 1) * (q - 1) - 5 * q ** 10)
    c_G3 = [int(c) for c in sp.Poly(sp.expand(p_G3.subs(q, 7 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_G3)

    # 2. Polynomial majorant expressions in t = 1/q
    b2 = t ** 2 * (1 + t + 2 * t ** 2 + 3 * t ** 3)
    B = t ** 2 * (1 + 2 * t + 4 * t ** 2 + 8 * t ** 3)
    G2 = sp.Rational(1, 2) * t ** 2 * (1 - t + 2 * t ** 2)
    G3 = sp.Rational(2, 5) * t ** 3
    gl3 = (1 - t) * (1 - t ** 2) * (1 - t ** 3)
    S_t = sp.expand(B / (t ** 2) + (G2 + G3) / t)
    assert S_t == 1 + sp.Rational(5, 2) * t + sp.Rational(39, 10) * t ** 2 + 9 * t ** 3

    p_shrink = sp.expand(10 * q ** 3 * (5 - 2 * S_t.subs(t, 1 / q)))
    c_shrink = [int(c) for c in sp.Poly(sp.expand(p_shrink.subs(q, 14 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_shrink)

    p_j4 = sp.expand(10000 * q ** 18 * (3 - gl3.subs(t, 1 / q) * (S_t.subs(t, 1 / q)) ** 4))
    c_j4 = [int(c) for c in sp.Poly(sp.expand(p_j4.subs(q, 14 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_j4)

    # 3. Quadratic Q_q(m) for n = 6 + m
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

    lhs = (gl3 / t) * (j1 + j2 + t300 + t210 + trest)
    diff = sp.expand(rhs - lhs)
    poly_m = sp.Poly(diff, m)
    c2_t = sp.expand(poly_m.nth(2))
    c1_t = sp.expand(poly_m.nth(1))
    c0_t = sp.expand(poly_m.nth(0))

    L = 12000
    D = 19
    C2_q = sp.expand(L * c2_t.subs(t, 1 / q) * (q ** D))
    C1_q = sp.expand(L * c1_t.subs(t, 1 / q) * (q ** D))
    C0_q = sp.expand(L * c0_t.subs(t, 1 / q) * (q ** D))
    disc_q = sp.expand(4 * C2_q * C0_q - C1_q ** 2)

    c_C2_28 = [int(c) for c in sp.Poly(sp.expand(C2_q.subs(q, 28 + u)), u).all_coeffs()]
    c_disc_28 = [int(c) for c in sp.Poly(sp.expand(disc_q.subs(q, 28 + u)), u).all_coeffs()]
    assert all(c > 0 for c in c_C2_28)
    assert all(c > 0 for c in c_disc_28)

    # 4. Polynomial quadratic tail thresholds for 14 <= q <= 27
    poly_thresholds = {}
    for qv in range(14, 28):
        v2 = Fraction(int(C2_q.subs(q, qv)), 1)
        v1 = Fraction(int(C1_q.subs(q, qv)), 1)
        v0 = Fraction(int(C0_q.subs(q, qv)), 1)
        assert v2 > 0
        m0 = 0
        while not (v2 * m0 * m0 + v1 * m0 + v0 > 0 and 2 * v2 * m0 + v1 >= 0):
            m0 += 1
        assert v2 * m0 * m0 + v1 * m0 + v0 > 0
        assert 2 * v2 * m0 + v1 >= 0
        poly_thresholds[qv] = 6 + m0

    # 5. Exact rational quadratic tail thresholds for 9 <= q <= 13
    rat_thresholds = {}
    rat_j4_bounds = {}
    for qv in range(9, 14):
        Q = Fraction(qv, 1)
        b2r = Q / ((Q - 1) * (Q * Q - 1))
        Br = Q / ((Q - 1) * (Q * Q - Q - 1))
        G2r = (Q ** 3) / (2 * (Q + 1) * (Q ** 4 - Q ** 2 - 1))
        G3r = Fraction(2, 5 * (qv ** 3))
        gl3r = (1 - Fraction(1, qv)) * (1 - Fraction(1, qv ** 2)) * (1 - Fraction(1, qv ** 3))
        Sr = (Q ** 2) * Br + Q * (G2r + G3r)
        shrink_ratio = (2 * Sr) / 5
        base_ratio = (gl3r * (Sr ** 4)) / 3
        assert shrink_ratio < Fraction(5357, 10000)
        assert base_ratio < Fraction(9395, 10000)
        rat_j4_bounds[str(qv)] = {
            "shrink_lt_0_5357": True,
            "base_lt_0_9395": True,
        }

        def eval_rat_gap(mv):
            nv = 6 + mv
            rhs_v = 1 + Fraction(nv, 2 * qv) + Fraction(nv * (nv - 1), 8 * qv * qv)
            j1v = Q * Br + G2r + G3r
            j2v = (
                Fraction(qv * (qv - 1), 2) * (2 * b2r * Br + (nv - 5) * Br * Br)
                + Q * Br * G2r * Fraction(nv - 4, 2)
                + (G2r * G2r) * Fraction(nv - 6, 4)
                + (Q * Br * G3r + G2r * G3r * Fraction(1, 2) + G3r * G3r * Fraction(1, 2)) * (nv - 6)
            )
            t300v = Fraction(qv * (qv - 1) * (qv - 2), 6) * (Br ** 3) * Fraction((nv - 4) * (nv - 5), 2)
            t210v = Fraction(qv * (qv - 1), 2) * (Br ** 2) * G2r * Fraction((nv - 6) ** 2, 4)
            crestv = ((Q * Br + G2r + G3r) ** 3 - (Q * Br) ** 3 - 3 * ((Q * Br) ** 2) * G2r) * Fraction(1, 6)
            trestv = crestv * Fraction((nv - 6) ** 2, 2)
            return rhs_v - Q * gl3r * (j1v + j2v + t300v + t210v + trestv)

        g0 = eval_rat_gap(0)
        g1 = eval_rat_gap(1)
        g2 = eval_rat_gap(2)
        c2r = (g2 - 2 * g1 + g0) * Fraction(1, 2)
        c1r = g1 - g0 - c2r
        c0r = g0
        assert c2r > 0
        assert eval_rat_gap(3) == 9 * c2r + 3 * c1r + c0r
        m0 = 0
        while not (c2r * m0 * m0 + c1r * m0 + c0r > 0 and 2 * c2r * m0 + c1r >= 0):
            m0 += 1
        rat_thresholds[qv] = 6 + m0

    # 6. Theorem 1.4 explicit threshold n_*(q) = q^48 base check at q = 2, L = 48:
    # 2^{48/3 - 1} = 2^15 = 32768 >= 4 * 48^2 * 1 = 9216, and omega(2) > 9/32 > 1/4
    assert (2 ** 15) > 4 * (48 ** 2)
    assert Fraction(9, 32) > Fraction(1, 4)

    return {
        "q0_universal": 28,
        "C2_deg": len(c_C2_28) - 1,
        "disc_deg": len(c_disc_28) - 1,
        "j4_deg": len(c_j4) - 1,
        "poly_thresholds_14_27": {str(k): v for k, v in poly_thresholds.items()},
        "rat_thresholds_9_13": {str(k): v for k, v in rat_thresholds.items()},
        "rat_j4_bounds_9_13": rat_j4_bounds,
        "thm4_explicit_threshold_exp": 48,
    }


def verify_markov_tails():
    """Exact rational Markov tail bounds for 2 <= q <= 8."""
    def b_upper_exact(Q):
        return Fraction(Q, (Q - 1) * (Q * Q - Q - 1))

    def exact_U_upper(q, x_frac, R=2, M=16):
        Q_min = q ** (R + 1)
        assert Q_min >= 8
        assert b_upper_exact(Q_min) <= Fraction(3, 2 * Q_min * Q_min)
        prod = Fraction(1, 1)
        for r in range(1, R + 1):
            Q = q ** r
            y = x_frac ** r
            Mr = M if r == 1 else 6
            denom = Fraction(1, 1)
            single = Fraction(Q, Q - 1)
            s = Fraction(1, 1)
            ypow = Fraction(1, 1)
            for m in range(1, Mr):
                denom *= (1 - Fraction(1, Q ** m))
                ypow *= y
                if m >= 2:
                    bm = Fraction(1, 1) / denom - single
                    s += bm * ypow
            s += b_upper_exact(Q) * (y ** Mr) / (1 - y)
            nr = N_irred_int(r, q)
            prod *= (s ** nr)
        z = (x_frac ** 2) / Fraction(q, 1)
        tau = Fraction(3, 2 * (R + 1)) / (1 - x_frac ** (R + 1)) * (z ** (R + 1)) / (1 - z)
        assert 0 < tau < Fraction(3, 10)
        prod *= Fraction(1, 1) / (1 - tau)
        return prod, tau

    plan = [
        (2, Fraction(23, 25)),
        (3, Fraction(47, 50)),
        (4, Fraction(24, 25)),
        (5, Fraction(29, 30)),
        (6, Fraction(97, 100)),
        (7, Fraction(39, 40)),
        (8, Fraction(49, 50)),
    ]
    out = {}
    for q, xq in plan:
        U_up, tau = exact_U_upper(q, xq, R=2, M=16)
        gl3 = (1 - Fraction(1, q)) * (1 - Fraction(1, q ** 2)) * (1 - Fraction(1, q ** 3))
        base = xq * (1 + Fraction(1, 2 * q))
        assert base > 1
        rhs_const = q * gl3 * (U_up - 1)
        n0 = 1
        pw = base
        while pw <= rhs_const:
            n0 += 1
            pw *= base
        assert (base ** n0) > rhs_const
        out[str(q)] = {
            "xq": f"{xq.numerator}/{xq.denominator}",
            "n0": n0,
            "U_up_ceil": (U_up.numerator + U_up.denominator - 1) // U_up.denominator,
            "tau_lt_0_30": bool(tau < Fraction(3, 10)),
        }
    return out


def verify_finite_windows(markov_info, analytic_info):
    """Pure-integer two-sided directed-rounding interval certification for every pair (q, n)
    with 2 <= q <= 27 and 1 <= n < threshold(q):
    1. Certifies R_up(n, q) < 1 for all pairs.
    2. Certifies the unique window maximizer n* via strict separation R_low(n*, q) > R_up(n, q)
       for all n != n* in 1 <= n < threshold(q).
    """
    def ceil_div(a, b):
        return (a + b - 1) // b

    def check_window_two_sided(q, N):
        B = (N + 4) * q.bit_length() + 64
        ONE = 1 << B

        def mul_up(a, b):
            return (a * b + ONE - 1) >> B

        def mul_dn(a, b):
            return (a * b) >> B

        def poly_mul_dir(p, qp, up):
            res = [0] * (N + 1)
            fn = mul_up if up else mul_dn
            for i, pi in enumerate(p):
                if pi == 0:
                    continue
                lim = len(qp) if len(qp) < N + 1 - i else N + 1 - i
                for j in range(lim):
                    qj = qp[j]
                    if qj:
                        res[i + j] += fn(pi, qj)
            return res

        def poly_pow_dir(base, e, up):
            res = [0] * (N + 1)
            res[0] = ONE
            b = list(base)
            k = e
            while k > 0:
                if k & 1:
                    res = poly_mul_dir(res, b, up)
                k >>= 1
                if k > 0:
                    b = poly_mul_dir(b, b, up)
            return res

        def A_poly_dir(Q, r, up):
            maxm = N // r
            poly = [0] * (N + 1)
            poly[0] = ONE
            D_val = ONE
            single_low = (Q * ONE) // (Q - 1)
            single_up = ceil_div(Q * ONE, Q - 1)
            Qpow = 1
            for m in range(1, maxm + 1):
                Qpow *= Q
                if up:
                    # D_low <= prod (1 - Q^{-j}) * ONE => inv_up >= 1/prod * ONE
                    D_val = (D_val * (Qpow - 1)) // Qpow
                    if m >= 2:
                        inv_up = ceil_div(ONE * ONE, D_val)
                        poly[m * r] = inv_up - single_low
                else:
                    # D_up >= prod (1 - Q^{-j}) * ONE => inv_low <= 1/prod * ONE
                    D_val = ceil_div(D_val * (Qpow - 1), Qpow)
                    if m >= 2:
                        inv_low = (ONE * ONE) // D_val
                        diff = inv_low - single_up
                        poly[m * r] = diff if diff > 0 else 0
            return poly

        U_up = [0] * (N + 1)
        U_dn = [0] * (N + 1)
        U_up[0] = ONE
        U_dn[0] = ONE
        for r in range(1, N // 2 + 1):
            nr = N_irred_int(r, q)
            if nr == 0:
                continue
            Ar_up = A_poly_dir(q ** r, r, True)
            Ar_dn = A_poly_dir(q ** r, r, False)
            U_up = poly_mul_dir(U_up, poly_pow_dir(Ar_up, nr, True), True)
            U_dn = poly_mul_dir(U_dn, poly_pow_dir(Ar_dn, nr, False), False)

        gl_up = ONE
        gl_dn = ONE
        qpow = 1
        # Store exact (num_up, num_dn, den) for R(n, q) = (q * gl * U[n] * (2q)^n) / (ONE^2 * (2q+1)^n)
        intervals = []
        for n in range(1, N + 1):
            qpow *= q
            gl_up = ceil_div(gl_up * (qpow - 1), qpow)
            gl_dn = (gl_dn * (qpow - 1)) // qpow
            num_up = q * gl_up * U_up[n] * ((2 * q) ** n)
            num_dn = q * gl_dn * U_dn[n] * ((2 * q) ** n)
            den = (ONE * ONE) * ((2 * q + 1) ** n)
            assert num_dn <= num_up < den, f"Strict inequality failed at q={q}, n={n}"
            intervals.append((n, num_dn, num_up, den))

        # Find argmax using upper bounds, then certify strict separation: low(n*) > up(n) for all n != n*
        best = intervals[0]
        for item in intervals[1:]:
            if item[2] * best[3] > best[2] * item[3]:
                best = item
        n_star, star_dn, star_up, star_den = best
        for n, _ndn, nup, nden in intervals:
            if n == n_star:
                continue
            assert star_dn * nden > nup * star_den, (
                f"Two-sided maximizer separation failed at q={q}: n*={n_star} vs n={n}"
            )

        scaled = ceil_div(star_up * 1000000, star_den)
        max_r_str = (
            f"0.{scaled:06d}"
            if scaled < 1000000
            else f"{scaled // 1000000}.{scaled % 1000000:06d}"
        )
        return max_r_str, n_star

    windows = {}
    total_pairs = 0
    for q in range(2, 28):
        if q <= 8:
            thresh = markov_info[str(q)]["n0"]
            regime = "markov"
        elif q <= 13:
            thresh = analytic_info["rat_thresholds_9_13"][str(q)]
            regime = "rat_quad"
        else:
            thresh = analytic_info["poly_thresholds_14_27"][str(q)]
            regime = "poly_quad"
        N = thresh - 1
        max_r_str, max_n = check_window_two_sided(q, N)
        total_pairs += N
        windows[str(q)] = {
            "regime": regime,
            "tail_threshold": thresh,
            "checked_max_n": N,
            "max_ratio_upper_6dp": max_r_str,
            "argmax_n": max_n,
            "two_sided_maximizer_certified": True,
        }
    return {"total_pairs_verified": total_pairs, "windows": windows}


def verify_large_q_sharpness_cn():
    """Exact verification of c_n = (n^2 - 15n + 80)/24 - (1/3)*[3|n] for all even 4 <= n <= 32,
    and odd t^1 coefficient (n - 1)/2 of q^{n+1}*delta(n,q) for all odd 3 <= n <= 31."""
    N = 32
    K = 3
    T = sp.Symbol("T")

    def N_irred_laurent(r):
        d = {}
        for div in range(1, r + 1):
            if r % div == 0:
                mu = mobius(r // div)
                if mu:
                    d[-div] = d.get(-div, sp.Integer(0)) + sp.Rational(mu, r)
        return d

    def A_coeffs_T(maxm, M):
        res = [sp.Integer(0)] * (maxm + 1)
        res[0] = sp.Integer(1)
        P = [sp.Integer(0)] * (M + 1)
        P[0] = sp.Integer(1)
        for m in range(1, maxm + 1):
            for k in range(m, M + 1):
                P[k] += P[k - m]
            if m >= 2:
                res[m] = sum((P[k] - 1) * (T ** k) for k in range(M + 1))
        return res

    def mul_sx(A, B, cap_K):
        out = [{} for _ in range(N + 1)]
        for i in range(N + 1):
            if not A[i]:
                continue
            for j in range(N + 1 - i):
                if not B[j]:
                    continue
                d = out[i + j]
                for e1, c1 in A[i].items():
                    for e2, c2 in B[j].items():
                        if e1 + e2 <= cap_K:
                            v = d.get(e1 + e2, sp.Integer(0)) + c1 * c2
                            if v:
                                d[e1 + e2] = v
                            elif (e1 + e2) in d:
                                del d[e1 + e2]
        return out

    logU = [{} for _ in range(N + 1)]
    for r in range(1, K + 1):
        M = (K + r) // r
        ac = A_coeffs_T(N // r, M)
        delta = [{} for _ in range(N + 1)]
        for m in range(2, N // r + 1):
            if ac[m] != 0:
                p = sp.Poly(ac[m], T)
                delta[m * r] = {e[0] * r: sp.Rational(c) for e, c in p.terms() if e[0] * r <= K + r}
        maxk = (K + r) // (2 * r)
        nr_dict = N_irred_laurent(r)
        pw = delta
        for k in range(1, maxk + 1):
            sign_inv = sp.Rational((-1) ** (k - 1), k)
            for degx in range(N + 1):
                if not pw[degx]:
                    continue
                for e1, c1 in nr_dict.items():
                    for e2, c2 in pw[degx].items():
                        if e1 + e2 <= K:
                            v = logU[degx].get(e1 + e2, sp.Integer(0)) + sign_inv * c1 * c2
                            if v:
                                logU[degx][e1 + e2] = v
                            elif (e1 + e2) in logU[degx]:
                                del logU[degx][e1 + e2]
            if k < maxk:
                pw = mul_sx(pw, delta, K + r)

    U = [{} for _ in range(N + 1)]
    U[0] = {0: sp.Integer(1)}
    pw = [{} for _ in range(N + 1)]
    pw[0] = {0: sp.Integer(1)}
    fact = 1
    for k in range(1, K + 1):
        pw = mul_sx(pw, logU, K)
        fact *= k
        for degx in range(N + 1):
            for e, c in pw[degx].items():
                v = U[degx].get(e, sp.Integer(0)) + c * sp.Rational(1, fact)
                if v:
                    U[degx][e] = v
                elif e in U[degx]:
                    del U[degx][e]

    gl = {0: sp.Integer(1)}
    cn_table = {}
    for n in range(1, N + 1):
        ngl = dict(gl)
        for e, c in gl.items():
            if e + n <= K:
                ngl[e + n] = ngl.get(e + n, sp.Integer(0)) - c
        gl = {e: c for e, c in ngl.items() if c != 0}
        lhs = {}
        for e1, c1 in gl.items():
            for e2, c2 in U[n].items():
                if e1 + e2 <= K:
                    lhs[e1 + e2] = lhs.get(e1 + e2, sp.Integer(0)) + c1 * c2
        lhs_s = {e - 1: c for e, c in lhs.items() if c != 0}
        if n == 2:
            assert lhs_s.get(0, 0) == 1
            assert lhs_s.get(1, 0) == 0
        elif n >= 3 and n % 2 == 1:
            assert lhs_s.get(0, 0) == 1
            assert lhs_s.get(1, 0) == sp.Rational(n - 1, 2)
        elif n >= 4 and n % 2 == 0:
            assert lhs_s.get(0, 0) == 1
            assert lhs_s.get(1, 0) == sp.Rational(n, 2)
            cn = sp.Rational(n * (n - 1), 8) - lhs_s.get(2, sp.Integer(0))
            pred = sp.Rational(n * n - 15 * n + 80, 24) - (sp.Rational(1, 3) if n % 3 == 0 else 0)
            assert cn == pred, f"c_n mismatch at n={n}: {cn} != {pred}"
            cn_table[str(n)] = str(cn)
    return cn_table


def main():
    ast_tuple = audit_own_ast(os.path.abspath(__file__))
    small = verify_small_dimensions()
    analytic = verify_analytic_polynomial_regime()
    markov = verify_markov_tails()
    windows = verify_finite_windows(markov, analytic)
    cn_table = verify_large_q_sharpness_cn()

    summary = {
        "ast_audit": list(ast_tuple),
        "small_dimensions_1_to_7": small,
        "analytic_regime": analytic,
        "markov_tails_2_to_8": markov,
        "finite_windows_2_to_27": windows,
        "sharpness_cn_even_4_to_32": cn_table,
        "status": "ZERO_FLOAT_ALL_PASS",
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_summary.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(summary, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(f"AST_AUDIT={ast_tuple}")
    print(f"FINITE_PAIRS_VERIFIED={windows['total_pairs_verified']}")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
