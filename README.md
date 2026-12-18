# Resolution of the Glasby-Praeger Conjecture on Uncyclic Matrices in M(n,q)

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript, exact zero-float verification scripts, high-precision numerical cross-checks, adversarial pytest suite, and Pure-Init Lean 4.36.0 formalization accompanying the paper:

> *Resolution of the Glasby-Praeger Conjecture on the Density of Uncyclic Matrices in M(n,q), Exact Constant Sharpness, and Sub-Exponential Asymptotics*

resolving Conjecture 3 of S. P. Glasby and C. E. Praeger (*J. Algebra* **322** (2009), no. 3, 766-790) unconditionally with strict inequality for every finite field $\mathbb{F}_q$ (and its necklace-polynomial continuation $\delta(n,q)$ for every integer $q \ge 2$) and every integer $n \ge 1$.

## Exact Verification Scope (Five Complementary Layers)

1. **Layer 1: Exact Zero-Float Verifier (`verify/verify_zero_float.py`, syntactic AST audit `(0, 0, 0)`):**
   - Exact symbolic computation of $\operatorname{unc}(n,q)$ for $2 \le n \le 7$ matching Glasby-Praeger Table 3 (and $\operatorname{unc}(1,q) = 0$), exact factorizations of $P_1, \dots, P_5$, and shifted-polynomial strict positivity ($q = 2 + u$) for $1 \le n \le 7$ and all $q \ge 2$.
   - Exact shifted-polynomial proofs of all four majorant inequalities ($q \ge 6, 14, 2, 7$), the $j \ge 4$ domination ($q \ge 14$, plus $2S^*/5 < 0.5357$ and $\operatorname{gl}(3,q)(S^*)^4/3 < 0.9395$ for $9 \le q \le 13$), and the universal negative-discriminant quadratic for all $q \ge 28$ and all $n \ge 6$.
   - Exact rational/polynomial quadratic tail thresholds for $9 \le q \le 27$ and exact rational Markov generating-function tail bounds (with $\tau_q < 0.30$) for $2 \le q \le 8$.
   - Two-sided directed-rounding pure-integer certification of all 1,204 finite pairs $(q, n)$ with $2 \le q \le 27$ and $1 \le n < n_{\mathrm{tail}}(q)$, proving both $R(n,q) < 1$ and strict maximizer separation $R_{\mathrm{low}}(n^*, q) > R_{\mathrm{up}}(n, q)$ ($n \neq n^*$).
   - Exact Laurent-series verification of $c_n = (n^2 - 15n + 80)/24 - \frac{1}{3}\mathbf{1}_{3 \mid n}$ for all even $4 \le n \le 32$ and Theorem 1.4 base threshold arithmetic ($2^{15} > 4 \cdot 48^2$, $9/32 > 1/4$).
2. **Layer 2: High-Precision Numerical Cross-Check (`verify/hp_check.py`, 50-digit working precision in `mpmath`):**
   - Cross-checks $b_\infty(Q) < \overline{b}(Q)$ ($10$ values of $Q \in [2,100]$), peak ratios $R(n,q)$ on explicit finite search windows $1 \le n \le N_q$ for $14$ values of $q \in [2, 100]$, $|q^2(1 - R(6,q)) - 3/4| < 0.03$ at $q = 100$, and finite-sample Theorem 1.4 Markov upper bounds (with rigorous geometric tail closure for $r \ge 50$) at $n \in \{50,100,150,220\}$ ($q = 2$) and $n \in \{50,100,150,160\}$ ($q = 3$).
3. **Layer 3: Adversarial Test Suite (`tests/test_all.py`, `pytest -W error`, 7 tests):**
   - First-principles brute-force matrix enumeration of $M(2,2)$ (16 matrices, $\operatorname{unc}=2$), $M(3,2)$ (512 matrices, $\operatorname{unc}=44$), $M(2,3)$ (81 matrices, $\operatorname{unc}=3$), and $M(2,5)$ (625 matrices, $\operatorname{unc}=5$).
   - Negative controls confirming sharpness failure at $\alpha = 499/1000 < 1/2$, discriminant sign change at $q = 27$ vs. $q = 28$, and uniqueness of $c_6 = 3/4$.
4. **Layer 4: Pure-Init Lean 4.36.0 Formalization (`lean/GlasbyPraeger/Certificates.lean`):**
   - Zero Mathlib, `-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms strictly $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ (zero `Classical.choice`).
   - Machine-checks 17 designated universally quantified integer-variable theorems (out of 38 declarations including helper lemmas): cleared-denominator positivity of $P_1, \dots, P_5$ ($\forall q \ge 2$), the four cleared-denominator majorant polynomials, inductive $j \ge 4$ domination ($\forall q \ge 14, \forall j \ge 4$), constructed integer quadratic positivity ($\forall q \ge 28, \forall m \in \mathbb{Z}$), scaled defect minimum $24 c_{2k} \ge 18$ ($\forall k \ge 2$), and integer AM-GM.
   - The Fine-Herstein identity, identification of supplied polynomials with matrix counts, formal series majorization, real-variable extensions, finite-window checks ($2 \le q \le 27$), and Laurent/asymptotic proofs are established in `paper/main.tex` and checked by the Python verification scripts.
5. **Layer 5: TeX Parity & Figure Generation (`verify/check_tex_parity.py`, `verify/make_figures.py`, `SHA256SUMS`):**
   - Parses Tables 1-3 and the displayed polynomials $P_1, \dots, P_5$ in `paper/main.tex` directly against the JSON certificates and `lean/AuditAxioms.lean` using exact rational comparisons, and enforces `sha256sum -c SHA256SUMS` after regenerating JSON artifacts in CI.

## Quick Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -v -W error tests/test_all.py
python verify/check_tex_parity.py
sha256sum --check SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean
```
