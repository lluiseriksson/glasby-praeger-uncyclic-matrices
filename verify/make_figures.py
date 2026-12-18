#!/usr/bin/env python3
"""
Generate publication-quality figures for the Glasby-Praeger Conjecture 3 paper
using 50-digit mpmath computations (zero low-precision approximations).
"""

import os
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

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


def compute_series(q, N):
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
        U = poly_mul(U, poly_pow(A_y, nr, N), N)

    gl = mp.mpf(1)
    ratios = []
    log_qndelta = []
    for n in range(1, N + 1):
        gl *= (1 - Qmp ** (-n))
        qnd = gl * U[n]
        rhs = ((1 + mp.mpf(1) / (2 * Qmp)) ** n) / Qmp
        ratios.append(float(qnd / rhs))
        log_qndelta.append(float(mp.log(qnd)) if qnd > 0 else float("nan"))
    return ratios, log_qndelta


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    fig_dir = os.path.join(os.path.dirname(here), "paper", "figures")
    os.makedirs(fig_dir, exist_ok=True)

    plt.rcParams.update({
        "font.size": 10,
        "axes.labelsize": 11,
        "axes.titlesize": 11,
        "legend.fontsize": 9,
        "figure.dpi": 200,
    })

    # Figure 1: Normalized ratio R(n, q) across n = 2..40 for q = 2, 3, 5, 10, 28, 100
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))
    qs1 = [2, 3, 5, 10, 28, 100]
    colors = ["#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd", "#17becf"]
    ns1 = list(range(2, 41))
    for q, col in zip(qs1, colors):
        rs, _ = compute_series(q, 40)
        ax1.plot(ns1, rs[1:], marker="o", markersize=2.6, linewidth=1.5, color=col, label=f"$q={q}$")
    ax1.axhline(1.0, color="black", linestyle="--", linewidth=1.1, label="Conjecture 3 ceiling ($R=1$)")
    ax1.set_xlabel("Matrix dimension $n$")
    ax1.set_ylabel(r"Normalized ratio $R(n,q) = \delta(n,q) / [q^{-1}(q^{-1} + \frac{1}{2}q^{-2})^n]$")
    ax1.set_title("Global Conjecture 3 Ratio Landscape ($2 \\leq n \\leq 40$)")
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower left", frameon=True)

    # Panel B: Zoom near R = 1 for n = 4..14 showing sharp peak at n = 6, 8
    ns_zoom = list(range(4, 15))
    for q, col in zip([3, 5, 10, 28, 100], colors[1:]):
        rs, _ = compute_series(q, 14)
        ax2.plot(ns_zoom, rs[3:14], marker="s", markersize=3.5, linewidth=1.6, color=col, label=f"$q={q}$")
    ax2.axhline(1.0, color="black", linestyle="--", linewidth=1.1)
    ax2.axvline(6, color="gray", linestyle=":", linewidth=1.0, label="Extremal $n=6$ ($c_6=3/4$)")
    ax2.set_xlabel("Matrix dimension $n$")
    ax2.set_ylabel(r"Normalized ratio $R(n,q)$")
    ax2.set_title("Peak Structure Near Unity ($4 \\leq n \\leq 14$)")
    ax2.set_ylim(0.90, 1.005)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(os.path.join(fig_dir, "fig1_ratio_landscape.png"), dpi=220)
    plt.close(fig)

    # Figure 2: Sub-exponential scaling log(q^n delta(n,q)) vs exponential ceiling and n^{1/3}/log_q(n)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))
    N2 = 160
    ns2 = list(range(2, N2 + 1))
    for q, col in zip([2, 3, 5], ["#1f77b4", "#ff7f0e", "#2ca02c"]):
        _, lq = compute_series(q, N2)
        exp_ceil = [float(n * mp.log(1 + mp.mpf(1) / (2 * q)) - mp.log(q)) for n in ns2]
        ax1.plot(ns2, lq[1:], linewidth=1.8, color=col, label=f"Exact $\\log(q^n\\delta(n,q))$, $q={q}$")
        ax1.plot(ns2, exp_ceil, linestyle="--", linewidth=1.1, color=col, alpha=0.75,
                 label=f"Conj. 3 bound, $q={q}$")
    ax1.set_xlabel("Matrix dimension $n$")
    ax1.set_ylabel(r"Log-excess $\log(q^n \delta(n,q))$")
    ax1.set_title("Sub-Exponential Excess vs. Exponential Bound")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", fontsize=8, frameon=True)

    # Panel B: Ratio log(q^n delta(n,q)) / (n^{1/3} / log_q(n)) for n = 20..160
    ns_s = list(range(20, N2 + 1))
    for q, col in zip([2, 3, 5], ["#1f77b4", "#ff7f0e", "#2ca02c"]):
        _, lq = compute_series(q, N2)
        scaled = [
            lq[n - 1] / float((mp.mpf(n) ** (mp.mpf(1) / 3)) / (mp.log(n) / mp.log(q)))
            for n in ns_s
        ]
        ax2.plot(ns_s, scaled, linewidth=1.8, color=col, label=f"$q={q}$")
    ax2.set_xlabel("Matrix dimension $n$")
    ax2.set_ylabel(r"$\log(q^n \delta(n,q)) \,/\, (n^{1/3} / \log_q n)$")
    ax2.set_title(r"Stabilization on the $\Theta_q(n^{1/3}/\log_q n)$ Scale")
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="best", frameon=True)

    fig.tight_layout()
    fig.savefig(os.path.join(fig_dir, "fig2_subexponential_scaling.png"), dpi=220)
    plt.close(fig)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
