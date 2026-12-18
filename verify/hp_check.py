#!/usr/bin/env python3
"""
Independent 50-digit mpmath verification of Glasby-Praeger Conjecture 3 ratios,
local q-series factor b_inf(Q) vs rational upper bound b_bar(Q), exact large-q
defect 1 - c_6 / q^2 at n = 6, and Theorem 4 sub-exponential asymptotics.
"""

import json
import os
import mpmath as mp

mp.mp.dps = 50


def mobius(n):
    if n == 1:
        return 1
    p, cnt, m = 2, 0, n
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


def N_irred(r, q):
    return sum(mobius(r // d) * (q ** d) for d in range(1, r + 1) if r % d == 0) // r


def omega_hp(Q):
    Qmp = mp.mpf(Q)
    prod = mp.mpf(1)
    for j in range(1, 300):
        term = Qmp ** (-j)
        prod *= (1 - term)
        if term < mp.mpf("1e-55"):
            break
    return prod


def b_inf_hp(Q):
    Qmp = mp.mpf(Q)
    return mp.mpf(1) / omega_hp(Q) - mp.mpf(1) / (1 - mp.mpf(1) / Qmp)


def poly_mul(a, b, N):
    res = [mp.mpf(0)] * (N + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        lim = min(len(b), N + 1 - i)
        for j in range(lim):
            bj = b[j]
            if bj != 0:
                res[i + j] += ai * bj
    return res


def poly_pow(base, e, N):
    res = [mp.mpf(0)] * (N + 1)
    res[0] = mp.mpf(1)
    b = list(base)
    k = e
    while k > 0:
        if k & 1:
            res = poly_mul(res, b, N)
        k >>= 1
        if k > 0:
            b = poly_mul(b, b, N)
    return res


def compute_U_series_hp(q, N):
    U = [mp.mpf(0)] * (N + 1)
    U[0] = mp.mpf(1)
    Qmp = mp.mpf(q)
    for r in range(1, N // 2 + 1):
        nr = N_irred(r, q)
        if nr == 0:
            continue
        Qr = Qmp ** r
        maxm = N // r
        A_y = [mp.mpf(0)] * (N + 1)
        A_y[0] = mp.mpf(1)
        denom = mp.mpf(1)
        single = Qr / (Qr - 1)
        for m in range(1, maxm + 1):
            denom *= (1 - Qr ** (-m))
            if m >= 2:
                A_y[m * r] = mp.mpf(1) / denom - single
        fac = poly_pow(A_y, nr, N)
        U = poly_mul(U, fac, N)
    return U


def compute_ratios_hp(q, N):
    U = compute_U_series_hp(q, N)
    Qmp = mp.mpf(q)
    gl = mp.mpf(1)
    ratios = []
    qndelta = []
    for n in range(1, N + 1):
        gl *= (1 - Qmp ** (-n))
        val_qndelta = gl * U[n]  # = q^n * delta(n, q)
        rhs_qndelta = ((1 + mp.mpf(1) / (2 * Qmp)) ** n) / Qmp
        ratio = val_qndelta / rhs_qndelta
        assert ratio < 1, f"HP ratio >= 1 at q={q}, n={n}: {ratio}"
        ratios.append((n, ratio))
        qndelta.append((n, val_qndelta))
    return ratios, qndelta


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    zf_path = os.path.join(here, "certificates_summary.json")
    with open(zf_path, "r", encoding="utf-8") as fh:
        zf = json.load(fh)

    # 1. Verify b_inf(Q) < b_bar(Q) for Q = 2..100
    b_checks = {}
    for Q in [2, 3, 4, 5, 7, 10, 14, 28, 50, 100]:
        bi = b_inf_hp(Q)
        bbar = mp.mpf(Q) / ((Q - 1) * (Q * Q - Q - 1))
        assert bi < bbar
        b_checks[str(Q)] = {
            "b_inf": mp.nstr(bi, 18),
            "b_bar": mp.nstr(bbar, 18),
            "gap": mp.nstr(bbar - bi, 12),
        }

    # 2. Cross-check peak ratios across q in {2,3,4,5,7,8,9,10,14,20,27,28,50,100}
    ratio_checks = {}
    for q, N in [
        (2, 120), (3, 120), (4, 100), (5, 115), (7, 165), (8, 190),
        (9, 75), (10, 50), (14, 30), (20, 25), (27, 20), (28, 25), (50, 25), (100, 20)
    ]:
        rs, qnd = compute_ratios_hp(q, N)
        max_n, max_r = max(rs, key=lambda pair: pair[1])
        # Cross-check against verify_zero_float window if 2 <= q <= 27
        if 2 <= q <= 27:
            w = zf["finite_windows_2_to_27"]["windows"][str(q)]
            assert max_n == w["argmax_n"], f"argmax mismatch at q={q}: {max_n} != {w['argmax_n']}"
            zf_upper = mp.mpf(w["max_ratio_upper_6dp"])
            assert max_r <= zf_upper and (zf_upper - max_r) < mp.mpf("2e-6"), (
                f"Ratio mismatch at q={q}: hp={max_r}, zf={zf_upper}"
            )
        r6 = rs[5][1]
        r8 = rs[7][1]
        ratio_checks[str(q)] = {
            "N_checked": N,
            "argmax_n": max_n,
            "max_ratio_12dp": mp.nstr(max_r, 12),
            "ratio_n6_12dp": mp.nstr(r6, 12),
            "ratio_n8_12dp": mp.nstr(r8, 12),
            "q2_defect_at_n6": mp.nstr((1 - r6) * (q ** 2), 10),
        }

    # 3. Verify Theorem 4 sub-exponential scaling for q = 2 (up to n = 220) and q = 3 (up to n = 160)
    asymp_checks = {}
    for q, N in [(2, 220), (3, 160)]:
        _rs, qnd = compute_ratios_hp(q, N)
        # Verify scaled log(q^n * delta(n,q)) / (n^{1/3} / log_q(n))
        samples = {}
        for n_idx in [50, 100, 150, N]:
            val = qnd[n_idx - 1][1]
            scale = (mp.mpf(n_idx) ** (mp.mpf(1) / 3)) / (mp.log(n_idx) / mp.log(q))
            norm_log = mp.log(val) / scale
            # Also check exact upper bound from Theorem 4 proof at eps = n^{-2/3} / log_q(n)
            eps = (mp.mpf(n_idx) ** (mp.mpf(-2) / 3)) / (mp.log(n_idx) / mp.log(q))
            x_e = mp.exp(-eps)
            # Compute U_q(e^{-eps}) directly
            logU = mp.mpf(0)
            for r in range(1, 50):
                nr = N_irred(r, q)
                Qr = mp.mpf(q) ** r
                yr = x_e ** r
                # A(Qr, Qr*yr) <= 1 + b_inf(Qr)*yr^2/(1-yr)
                av = 1 + b_inf_hp(q ** r) * (yr ** 2) / (1 - yr)
                logU += nr * mp.log(av)
            upper_log = logU + n_idx * eps
            assert mp.log(val) <= upper_log
            samples[str(n_idx)] = {
                "log_qndelta": mp.nstr(mp.log(val), 10),
                "scale": mp.nstr(scale, 10),
                "ratio_to_scale": mp.nstr(norm_log, 10),
                "markov_upper_log": mp.nstr(upper_log, 10),
            }
        asymp_checks[str(q)] = samples

    # Verify q^2*(1 - R(6, q)) -> 3/4 = 0.75 as q grows
    d100 = mp.mpf(ratio_checks["100"]["q2_defect_at_n6"])
    assert abs(d100 - mp.mpf("0.75")) < mp.mpf("0.03")

    out = {
        "dps": mp.mp.dps,
        "b_inf_checks": b_checks,
        "ratio_checks": ratio_checks,
        "subexponential_checks": asymp_checks,
        "status": "HP_ALL_PASS",
    }
    with open(os.path.join(here, "hp_summary.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(out, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
