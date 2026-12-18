# Resolution of the Glasby-Praeger Conjecture on Uncyclic Matrices in M(n,q)

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript, exact zero-float verification scripts, independent 50-digit high-precision checks, adversarial pytest suite, and Pure-Init Lean 4.36.0 formalization accompanying the paper:

> *Resolution of the Glasby-Praeger Conjecture on the Density of Uncyclic Matrices in M(n,q), Exact Constant Sharpness, and Sub-Exponential Asymptotics*

resolving Conjecture 3 of S. P. Glasby and C. E. Praeger (*J. Algebra* **322** (2009), no. 3, 766-790) unconditionally with strict inequality for every integer $q \ge 2$ and every integer $n \ge 1$.

## Exact Verification Scope

1. **Exact Zero-Float Verifier (`verify/verify_zero_float.py`, AST audit `(0, 0, 0)`):**
   - Exact symbolic computation of $\operatorname{unc}(n,q)$ for $1 \le n \le 7$ matching Glasby-Praeger Table 2 and shifted-polynomial strict positivity ($q = 2 + u$) for $1 \le n \le 7$ and all $q \ge 2$.
   - Exact shifted-polynomial proofs of all four majorant inequalities ($q \ge 6, 14, 2, 7$), the $j \ge 4$ domination ($q \ge 14$), and the universal negative-discriminant quadratic for all $q \ge 28$ and all $n \ge 6$.
   - Exact rational/polynomial quadratic tail thresholds for $9 \le q \le 27$ and exact rational Markov generating-function tail bounds for $2 \le q \le 8$.
   - Directed-rounding pure-integer certification of all 1,204 finite pairs $(q, n)$ with $2 \le q \le 27$ and $1 \le n < n_{\mathrm{tail}}(q)$.
   - Exact Laurent-series verification of $c_n = (n^2 - 15n + 80)/24 - \frac{1}{3}\mathbf{1}_{3 \mid n}$ for all even $4 \le n \le 32$.
2. **Independent 50-Digit High-Precision Check (`verify/hp_check.py`):**
   - Cross-checks $b_\infty(Q) < \overline{b}(Q)$ ($Q \in \{2,3,4,5,7,10,14,28,50,100\}$), peak ratios $R(n,q)$ for 14 values of $q \in [2, 100]$, convergence $q^2(1 - R(6,q)) \to 3/4$, and Theorem 4 sub-exponential bounds up to $n = 220$ ($q = 2$) and $n = 160$ ($q = 3$).
3. **Adversarial Test Suite (`tests/test_all.py`, `pytest -W error`):**
   - Direct brute-force matrix enumeration of $M(2,2)$ (16 matrices), $M(3,2)$ (512 matrices), $M(2,3)$ (81 matrices), and $M(2,5)$ (625 matrices) confirming $\operatorname{unc}(n,q)$ from the primary-component definition.
   - Negative controls confirming failure for $\alpha = 499/1000 < 1/2$, discriminant sign change at $q = 27$ vs. $q = 28$, and uniqueness of $c_6 = 3/4$.
4. **Pure-Init Lean 4.36.0 Formalization (`lean/GlasbyPraeger/Certificates.lean`):**
   - Zero Mathlib, `-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms strictly $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ (zero `Classical.choice`).
   - Machine-checks 17 universally quantified theorems over `Int`/`Nat`: polynomial reflection engine, small dimensions $n \in \{1,2,3,4,5\}$ ($\forall q \ge 2$), the four majorant inequalities, inductive $j \ge 4$ domination ($\forall q \ge 14, \forall j \ge 4$), universal quadratic positivity ($\forall q \ge 28, \forall m \in \mathbb{Z}$), unique global minimum $c_6 = 3/4$ ($\forall k \ge 2$), and integer AM-GM.
   - The Fine-Herstein identity, formal series majorization, finite-window directed-rounding checks ($2 \le q \le 27$), and Theorem 4 asymptotics are proved in `paper/main.tex` and checked by the Python verification scripts.
5. **TeX Parity & Integrity (`verify/check_tex_parity.py`, `SHA256SUMS`):**
   - Parses Table 1 and Table 2 cells in `paper/main.tex` directly against the JSON certificates and enforces `sha256sum -c SHA256SUMS` in CI.

## Quick Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -v -W error tests/test_all.py
python verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
cd .. && sha256sum -c SHA256SUMS
```
