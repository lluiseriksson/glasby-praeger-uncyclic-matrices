/-
  Pure-Init Lean 4.36.0 formalization of the universal algebraic and polynomial
  certificates in the resolution of Glasby-Praeger Conjecture 3 (J. Algebra 322, 2009).

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  All universal theorems are proved over Int/Nat via verified polynomial-ring
  reflection and structural induction.
-/

namespace GlasbyPraeger

/-! ## 1. Verified Polynomial Ring Reflection over `Int` -/

/-- Horner evaluation of a polynomial represented as `[c_0, c_1, ..., c_d]`. -/
def evalPoly : List Int -> Int -> Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : List Int -> List Int -> List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyNeg : List Int -> List Int
  | [] => []
  | p :: ps => (-p) :: polyNeg ps

def polySub (ps qs : List Int) : List Int :=
  polyAdd ps (polyNeg qs)

def polyScale (k : Int) : List Int -> List Int
  | [] => []
  | p :: ps => (k * p) :: polyScale k ps

def polyMul : List Int -> List Int -> List Int
  | [], _ => []
  | p :: ps, qs => polyAdd (polyScale p qs) (0 :: polyMul ps qs)

def polyPow (p : List Int) : Nat -> List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def trimSingleton : Int -> List Int
  | Int.ofNat 0 => []
  | Int.ofNat (k + 1) => [Int.ofNat (k + 1)]
  | Int.negSucc k => [Int.negSucc k]

/-- Strip trailing zeros (preserves `evalPoly`). -/
def polyTrim : List Int -> List Int
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => trimSingleton c
    | ts => c :: ts

/-- Shift `p(x)` to `p(k + u)` as a polynomial in `u`. -/
def polyShift (k : Int) : List Int -> List Int
  | [] => []
  | c :: cs => polyAdd [c] (polyMul [k, 1] (polyShift k cs))

def intIsNonneg : Int -> Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intIsPos : Int -> Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

def allNonneg : List Int -> Bool
  | [] => true
  | c :: cs => intIsNonneg c && allNonneg cs

def allNonnegConstPos : List Int -> Bool
  | [] => false
  | c :: cs => intIsPos c && allNonneg cs

theorem evalPoly_add (ps qs : List Int) (x : Int) :
    evalPoly (polyAdd ps qs) x = evalPoly ps x + evalPoly qs x := by
  induction ps generalizing qs with
  | nil => simp [polyAdd, evalPoly]
  | cons p ps ih =>
    cases qs with
    | nil => simp [polyAdd, evalPoly]
    | cons q qs =>
      simp only [polyAdd, evalPoly, ih qs]
      rw [Int.mul_add]
      omega

theorem evalPoly_neg (ps : List Int) (x : Int) :
    evalPoly (polyNeg ps) x = -evalPoly ps x := by
  induction ps with
  | nil => simp [polyNeg, evalPoly]
  | cons p ps ih =>
    simp only [polyNeg, evalPoly, ih]
    rw [Int.mul_neg]
    omega

theorem evalPoly_sub (ps qs : List Int) (x : Int) :
    evalPoly (polySub ps qs) x = evalPoly ps x - evalPoly qs x := by
  rw [polySub, evalPoly_add, evalPoly_neg]
  omega

theorem evalPoly_scale (k : Int) (ps : List Int) (x : Int) :
    evalPoly (polyScale k ps) x = k * evalPoly ps x := by
  induction ps with
  | nil => simp [polyScale, evalPoly]
  | cons p ps ih =>
    simp only [polyScale, evalPoly, ih]
    rw [Int.mul_add]
    have hcomm : x * (k * evalPoly ps x) = k * (x * evalPoly ps x) := by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    rw [hcomm]

theorem evalPoly_mul (ps qs : List Int) (x : Int) :
    evalPoly (polyMul ps qs) x = evalPoly ps x * evalPoly qs x := by
  induction ps with
  | nil => simp [polyMul, evalPoly]
  | cons p ps ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih]
    rw [Int.zero_add, Int.add_mul, Int.mul_assoc]

theorem evalPoly_pow (p : List Int) (n : Nat) (x : Int) :
    evalPoly (polyPow p n) x = (evalPoly p x) ^ n := by
  induction n with
  | zero => simp [polyPow, evalPoly]
  | succ n ih =>
    simp only [polyPow, evalPoly_mul, ih]
    rw [Int.pow_succ, Int.mul_comm]

theorem evalPoly_trimSingleton (c x : Int) :
    evalPoly (trimSingleton c) x = c := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => simp [trimSingleton, evalPoly]
  | negSucc k => simp [trimSingleton, evalPoly]

theorem evalPoly_trim (ps : List Int) (x : Int) :
    evalPoly (polyTrim ps) x = evalPoly ps x := by
  induction ps with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyTrim]
    cases h : polyTrim cs with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      rw [evalPoly_trimSingleton, ← ih]
      simp
    | cons t ts =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      rw [ih]

theorem evalPoly_shift (k : Int) (ps : List Int) (u : Int) :
    evalPoly (polyShift k ps) u = evalPoly ps (k + u) := by
  induction ps with
  | nil => simp [polyShift, evalPoly]
  | cons c cs ih =>
    simp only [polyShift, evalPoly_add, evalPoly_mul, evalPoly, ih]
    simp

theorem intIsNonneg_spec (c : Int) (h : intIsNonneg c = true) : 0 <= c := by
  cases c with
  | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le n)
  | negSucc k => cases h

theorem intIsPos_spec (c : Int) (h : intIsPos c = true) : 0 < c := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => cases h
    | succ k => exact Int.ofNat_lt.mpr (Nat.succ_pos k)
  | negSucc k => cases h

private theorem my_mul_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le (m * n))
    | negSucc n => exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero n)) hb)
  | negSucc m => exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero m)) ha)

private theorem my_add_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.zero_le (m + n))
    | negSucc n => exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero n)) hb)
  | negSucc m => exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero m)) ha)

private theorem my_add_pos_nonneg {a b : Int} (ha : 0 < a) (hb : 0 <= b) : 0 < a + b := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (Int.lt_irrefl 0 ha)
    | succ m' =>
      cases b with
      | ofNat n =>
        have hpos : 0 < (m' + 1) + n := Nat.add_pos_left (Nat.succ_pos m') n
        exact Int.ofNat_lt.mpr hpos
      | negSucc n => exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero n)) hb)
  | negSucc m => exact False.elim (Int.lt_asymm ha (Int.negSucc_lt_zero m))

theorem evalPoly_nonneg_of_allNonneg (ps : List Int) (x : Int)
    (hx : 0 <= x) (h : allNonneg ps = true) : 0 <= evalPoly ps x := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    simp only [allNonneg, Bool.and_eq_true] at h
    simp only [evalPoly]
    exact my_add_nonneg (intIsNonneg_spec c h.1) (my_mul_nonneg hx (ih h.2))

theorem evalPoly_pos_of_allNonnegConstPos (ps : List Int) (x : Int)
    (hx : 0 <= x) (h : allNonnegConstPos ps = true) : 0 < evalPoly ps x := by
  cases ps with
  | nil => cases h
  | cons c cs =>
    simp only [allNonnegConstPos, Bool.and_eq_true] at h
    simp only [evalPoly]
    exact my_add_pos_nonneg (intIsPos_spec c h.1) (my_mul_nonneg hx (evalPoly_nonneg_of_allNonneg cs x hx h.2))

theorem evalPoly_pos_ge (p : List Int) (k q : Int) (hq : k <= q)
    (hshift : allNonnegConstPos (polyShift k (polyTrim p)) = true) : 0 < evalPoly p q := by
  have hu : 0 <= q - k := Int.sub_nonneg.mpr hq
  have h1 : 0 < evalPoly (polyShift k (polyTrim p)) (q - k) :=
    evalPoly_pos_of_allNonnegConstPos (polyShift k (polyTrim p)) (q - k) hu hshift
  rw [evalPoly_shift, evalPoly_trim] at h1
  have hkq : k + (q - k) = q := by rw [Int.add_comm, Int.sub_add_cancel]
  rw [hkq] at h1
  exact h1

/-! ## 2. Elementary Combinatorial Inequalities -/

theorem sq_nonneg (x : Int) : 0 <= x * x := by
  if h : 0 <= x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Exact integer AM-GM used to bound `[x^n] x^8 / ((1-x)^2 (1-x^2)) <= (n-6)^2 / 4`. -/
theorem am_gm_int (a b : Int) : 4 * a * b <= (a + b) * (a + b) := by
  have hsq : 0 <= (a - b) * (a - b) := sq_nonneg (a - b)
  have hexp : (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : b * a = a * b := Int.mul_comm b a
    have h4 : 4 * a * b = 4 * (a * b) := Int.mul_assoc 4 a b
    rw [hcomm, h4]
    omega
  omega

/-- Unique global minimum of `24 * c_n = n^2 - 15n + 80 - 8 * [3 | n]` over all even `n = 2k >= 4`
    occurs strictly at `n = 6` (`k = 3`), where `24 * c_6 = 18` (`c_6 = 3/4`). -/
def scaledCn (k : Nat) : Nat :=
  let n := 2 * k
  n * n + 80 - 15 * n - (if n % 3 = 0 then 8 else 0)

theorem cn_global_min_at_6 (k : Nat) (hk : 2 <= k) :
    18 <= scaledCn k /\ (scaledCn k = 18 <-> k = 3) := by
  by_cases hsmall : k <= 7
  · have : k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h8 : 8 <= k := by omega
    have hmul : 4 * k * k >= 32 * k := by
      have h1 : 4 * k * k = (4 * k) * k := rfl
      have h2 : 32 * k = (4 * 8) * k := by omega
      rw [h1, h2]
      exact Nat.mul_le_mul_right k (by omega)
    have hsq : 2 * k * (2 * k) = 4 * k * k := by
      have a1 : 2 * k * (2 * k) = 2 * (k * 2) * k := by
        rw [Nat.mul_assoc 2 k (2 * k), ← Nat.mul_assoc k 2 k, ← Nat.mul_assoc 2 (k * 2) k]
      have a2 : k * 2 = 2 * k := Nat.mul_comm k 2
      have a3 : 2 * (2 * k) = 4 * k := by omega
      rw [a1, a2, a3]
    have hstep : 19 <= scaledCn k := by
      unfold scaledCn
      by_cases h3 : (2 * k) % 3 = 0
      · simp only [h3, ↓reduceIte]
        rw [hsq]
        omega
      · simp only [h3, ↓reduceIte]
        rw [hsq]
        omega
    constructor
    · omega
    · constructor
      · intro heq; omega
      · intro hk3; omega

/-! ## 3. Small Dimensions `1 <= n <= 5` for ALL `q >= 2` -/

/-- Exact `unc(n,q)` polynomials for `n = 1..5` (matching Glasby-Praeger Table 2). -/
def unc1_poly : List Int := [0]
def unc2_poly : List Int := [0, 1]
def unc3_poly : List Int := [0, 0, -1, 0, 1, 1]
def unc4_poly : List Int := [0, 0, 0, 0, 1, -1, 0, -2, 0, 0, 2, 1]
def unc5_poly : List Int := [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, 0, -1, -3, -2, -1, 1, 2, 2, 1]

/-- Cleared-denominator strict gap `(2q+1)^n * q^{n^2} - 2^n * q^{2n+1} * unc(n,q)` as a polynomial in `q`. -/
def smallGapPoly (n : Nat) (uncP : List Int) : List Int :=
  polySub
    (polyMul (polyPow [1, 2] n) (polyPow [0, 1] (n * n)))
    (polyScale ((2 : Int) ^ n) (polyMul (polyPow [0, 1] (2 * n + 1)) uncP))

theorem conj3_n1 (q : Int) (hq : 2 <= q) :
    0 < evalPoly (smallGapPoly 1 unc1_poly) q := by
  exact evalPoly_pos_ge (smallGapPoly 1 unc1_poly) 2 q hq (by decide)

theorem conj3_n2 (q : Int) (hq : 2 <= q) :
    0 < evalPoly (smallGapPoly 2 unc2_poly) q := by
  exact evalPoly_pos_ge (smallGapPoly 2 unc2_poly) 2 q hq (by decide)

theorem conj3_n3 (q : Int) (hq : 2 <= q) :
    0 < evalPoly (smallGapPoly 3 unc3_poly) q := by
  exact evalPoly_pos_ge (smallGapPoly 3 unc3_poly) 2 q hq (by decide)

theorem conj3_n4 (q : Int) (hq : 2 <= q) :
    0 < evalPoly (smallGapPoly 4 unc4_poly) q := by
  exact evalPoly_pos_ge (smallGapPoly 4 unc4_poly) 2 q hq (by decide)

theorem conj3_n5 (q : Int) (hq : 2 <= q) :
    0 < evalPoly (smallGapPoly 5 unc5_poly) q := by
  exact evalPoly_pos_ge (smallGapPoly 5 unc5_poly) 2 q hq (by decide)

/-! ## 4. Four Elementary Rational-to-Polynomial Majorant Bounds -/

/-- `b_2(q) < t^2 (1 + t + 2t^2 + 3t^3)` for all `q >= 6`, cleared to `q^3 - 4q^2 - q + 3 > 0`. -/
def b2_cert_poly : List Int := [3, -1, -4, 1]

theorem bound_b2_poly (q : Int) (hq : 6 <= q) :
    0 < evalPoly b2_cert_poly q := by
  exact evalPoly_pos_ge b2_cert_poly 6 q hq (by decide)

/-- `b_bar(q) < t^2 (1 + 2t + 4t^2 + 8t^3)` for all `q >= 14`, cleared to `q^3 - 14q^2 + 4q + 8 > 0`. -/
def binf_cert_poly : List Int := [8, 4, -14, 1]

theorem bound_binf_poly (q : Int) (hq : 14 <= q) :
    0 < evalPoly binf_cert_poly q := by
  exact evalPoly_pos_ge binf_cert_poly 14 q hq (by decide)

/-- `N(2,q) b_bar(q^2) < (1/2) t^2 (1 - t + 2t^2)` for all `q >= 2`, cleared to `2q^4 - 2q^3 - 2q^2 - q - 2 > 0`. -/
def G2_cert_poly : List Int := [-2, -1, -2, -2, 2]

theorem bound_G2_poly (q : Int) (hq : 2 <= q) :
    0 < evalPoly G2_cert_poly q := by
  exact evalPoly_pos_ge G2_cert_poly 2 q hq (by decide)

/-- `Gamma_3(q) <= (2/5) q^{-3}` for all `q >= 7`, cleared to `6(q^3-1)(q^6-q^3-1)(q-1) - 5q^10 > 0`. -/
def G3_cert_poly : List Int :=
  polySub
    (polyScale 6 (polyMul (polyMul [-1, 0, 0, 1] [-1, 0, 0, -1, 0, 0, 1]) [-1, 1]))
    (polyScale 5 (polyPow [0, 1] 10))

theorem bound_G3_const (q : Int) (hq : 7 <= q) :
    0 < evalPoly G3_cert_poly q := by
  exact evalPoly_pos_ge G3_cert_poly 7 q hq (by decide)

/-! ## 5. Universal `j >= 4` Term-by-Term Binomial Domination (`q >= 14`, all `j >= 4`) -/

/-- `gl3_P(q) = (q-1)(q^2-1)(q^3-1) = q^6 * gl(3, q)`. -/
def gl3_P : List Int :=
  polyMul [-1, 1] (polyMul [-1, 0, 1] [-1, 0, 0, 1])

/-- `S_P(q) = 10 q^3 S(1/q) = 10 q^3 + 25 q^2 + 39 q + 90`. -/
def S_P : List Int := [90, 39, 25, 10]

/-- `5 - 2 S(1/q) > 0` cleared by `10 q^3`: `50 q^3 - 2 S_P(q) > 0`. -/
def shrink_poly : List Int :=
  polySub (polyScale 50 (polyPow [0, 1] 3)) (polyScale 2 S_P)

/-- `3 - gl(3,q) S(1/q)^4 > 0` cleared by `10^4 q^18`: `30000 q^18 - gl3_P(q) S_P(q)^4 > 0`. -/
def j4_base_poly : List Int :=
  polySub (polyScale 30000 (polyPow [0, 1] 18)) (polyMul gl3_P (polyPow S_P 4))

theorem j4_ratio_shrink (q : Int) (hq : 14 <= q) :
    2 * evalPoly S_P q < 5 * (10 * q ^ 3) := by
  have h := evalPoly_pos_ge shrink_poly 14 q hq (by decide)
  have hdef : evalPoly shrink_poly q = 50 * q ^ 3 - 2 * evalPoly S_P q := by
    simp only [shrink_poly, evalPoly_sub, evalPoly_scale, evalPoly_pow, evalPoly]
    simp
  rw [hdef] at h
  omega

theorem j4_base_lt_one (q : Int) (hq : 14 <= q) :
    evalPoly gl3_P q * (evalPoly S_P q) ^ 4 < 3 * (10 * q ^ 3) ^ 4 * q ^ 6 := by
  have h := evalPoly_pos_ge j4_base_poly 14 q hq (by decide)
  have hdef : evalPoly j4_base_poly q = 30000 * q ^ 18 - evalPoly gl3_P q * (evalPoly S_P q) ^ 4 := by
    simp only [j4_base_poly, evalPoly_sub, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly]
    simp
  rw [hdef] at h
  have hpow : 3 * (10 * q ^ 3) ^ 4 * q ^ 6 = 30000 * q ^ 18 := by
    have h1 : (10 * q ^ 3) ^ 4 = (10 : Int) ^ 4 * (q ^ 3) ^ 4 := Int.mul_pow
    have h2 : (q ^ 3) ^ 4 = q ^ 12 := by rw [← Int.pow_mul]
    rw [h1, h2]
    have h3 : (10 : Int) ^ 4 = 10000 := by decide
    rw [h3]
    have h4 : 3 * (10000 * q ^ 12) * q ^ 6 = 30000 * (q ^ 12 * q ^ 6) := by
      have a1 : 3 * (10000 * q ^ 12) = 30000 * q ^ 12 := by omega
      rw [a1, Int.mul_assoc]
    rw [h4, ← Int.pow_add]
  rw [hpow]
  omega

def factInt : Nat -> Int
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Int) * factInt n

private theorem mul_reassoc_lhs (X Y Z : Int) :
    X * 2 * (Y * Z) = X * Y * (2 * Z) := by
  rw [Int.mul_assoc X 2 (Y * Z), ← Int.mul_assoc 2 Y Z, Int.mul_comm 2 Y, Int.mul_assoc Y 2 Z, ← Int.mul_assoc X Y (2 * Z)]

private theorem mul_reassoc_rhs (F K Q6 P Q3 : Int) :
    K * F * Q6 * (P * Q3) = F * Q6 * P * (K * Q3) := by
  rw [Int.mul_comm K F, Int.mul_assoc F K Q6, Int.mul_comm K Q6, ← Int.mul_assoc F Q6 K]
  rw [Int.mul_assoc (F * Q6) K (P * Q3), ← Int.mul_assoc K P Q3, Int.mul_comm K P, Int.mul_assoc P K Q3, ← Int.mul_assoc (F * Q6) P (K * Q3)]

/-- Universal inductive domination for ALL `q >= 14` and ALL `j >= 4`:
    `gl3_P(q) * 2^{j-1} * S_P(q)^j < j! * q^6 * (10 q^3)^j`. -/
theorem j_ge_4_domination (q : Int) (j : Nat) (hq : 14 <= q) (hj : 4 <= j) :
    evalPoly gl3_P q * (2 : Int) ^ (j - 1) * (evalPoly S_P q) ^ j
      < factInt j * q ^ 6 * (10 * q ^ 3) ^ j := by
  have hS_pos : 0 < evalPoly S_P q := by
    have hq0 : 0 <= q := by omega
    exact evalPoly_pos_of_allNonnegConstPos S_P q hq0 (by decide)
  have hq3_pos : 0 < 10 * q ^ 3 := by
    have hq2 : 0 < q * q := Int.mul_pos (by omega) (by omega)
    have hq3 : 0 < q * (q * q) := Int.mul_pos (by omega) hq2
    have heq : q ^ 3 = q * (q * q) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
      rw [Int.mul_comm q (q * q), Int.mul_assoc]
    omega
  have hshrink : 2 * evalPoly S_P q < 5 * (10 * q ^ 3) := j4_ratio_shrink q hq
  obtain ⟨d, rfl⟩ : exists d, j = 4 + d := ⟨j - 4, by omega⟩
  induction d with
  | zero =>
    have hbase := j4_base_lt_one q hq
    have hf4 : factInt 4 = 24 := by decide
    have h23 : (2 : Int) ^ (4 + 0 - 1) = 8 := by decide
    simp only [Nat.add_zero]
    rw [hf4, h23]
    have hL : evalPoly gl3_P q * 8 * evalPoly S_P q ^ 4 = 8 * (evalPoly gl3_P q * evalPoly S_P q ^ 4) := by
      rw [Int.mul_comm (evalPoly gl3_P q) 8, Int.mul_assoc]
    have hR : 24 * q ^ 6 * (10 * q ^ 3) ^ 4 = 8 * (3 * (10 * q ^ 3) ^ 4 * q ^ 6) := by
      have hcomm : q ^ 6 * (10 * q ^ 3) ^ 4 = (10 * q ^ 3) ^ 4 * q ^ 6 := Int.mul_comm _ _
      rw [Int.mul_assoc 24, hcomm]
      have h24 : 24 * ((10 * q ^ 3) ^ 4 * q ^ 6) = 8 * (3 * ((10 * q ^ 3) ^ 4 * q ^ 6)) := by omega
      rw [h24, ← Int.mul_assoc 3]
    rw [hL, hR]
    exact Int.mul_lt_mul_of_pos_left hbase (by omega)
  | succ d ih =>
    have hih := ih (by omega)
    have h2s : (2 : Int) ^ (4 + (d + 1) - 1) = (2 : Int) ^ (4 + d - 1) * 2 := by
      have hexp : 4 + (d + 1) - 1 = (4 + d - 1) + 1 := by omega
      rw [hexp, Int.pow_succ]
    have hSstep : evalPoly S_P q ^ (4 + (d + 1)) = evalPoly S_P q ^ (4 + d) * evalPoly S_P q := by
      have hexp : 4 + (d + 1) = (4 + d) + 1 := by omega
      rw [hexp, Int.pow_succ]
    have hQstep : (10 * q ^ 3) ^ (4 + (d + 1)) = (10 * q ^ 3) ^ (4 + d) * (10 * q ^ 3) := by
      have hexp : 4 + (d + 1) = (4 + d) + 1 := by omega
      rw [hexp, Int.pow_succ]
    have hfstep : factInt (4 + (d + 1)) = ((4 + d + 1 : Nat) : Int) * factInt (4 + d) := by
      have hexp : 4 + (d + 1) = (4 + d) + 1 := by omega
      rw [hexp, factInt]
    have h2S_pos : 0 < 2 * evalPoly S_P q := by omega
    have hstep1 :
        (evalPoly gl3_P q * (2 : Int) ^ (4 + d - 1) * evalPoly S_P q ^ (4 + d)) * (2 * evalPoly S_P q)
          < (factInt (4 + d) * q ^ 6 * (10 * q ^ 3) ^ (4 + d)) * (2 * evalPoly S_P q) :=
      Int.mul_lt_mul_of_pos_right hih h2S_pos
    have hLHS :
        evalPoly gl3_P q * (2 : Int) ^ (4 + (d + 1) - 1) * evalPoly S_P q ^ (4 + (d + 1))
          = (evalPoly gl3_P q * (2 : Int) ^ (4 + d - 1) * evalPoly S_P q ^ (4 + d)) * (2 * evalPoly S_P q) := by
      rw [h2s, hSstep, ← Int.mul_assoc (evalPoly gl3_P q) ((2 : Int) ^ (4 + d - 1)) 2]
      exact mul_reassoc_lhs _ _ _
    have hRpos : 0 < factInt (4 + d) * q ^ 6 * (10 * q ^ 3) ^ (4 + d) := by
      have hfp : 0 < factInt (4 + d) := by
        clear hih hstep1 hLHS
        induction (4 + d) with
        | zero => simp [factInt]
        | succ k ihk =>
          rw [factInt]
          exact Int.mul_pos (by omega) ihk
      have hq6p : 0 < q ^ 6 := Int.pow_pos (by omega)
      have hqp : 0 < (10 * q ^ 3) ^ (4 + d) := Int.pow_pos hq3_pos
      exact Int.mul_pos (Int.mul_pos hfp hq6p) hqp
    have h5le : 5 * (10 * q ^ 3) <= ((4 + d + 1 : Nat) : Int) * (10 * q ^ 3) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hstep2 :
        (factInt (4 + d) * q ^ 6 * (10 * q ^ 3) ^ (4 + d)) * (2 * evalPoly S_P q)
          < (factInt (4 + d) * q ^ 6 * (10 * q ^ 3) ^ (4 + d)) * (((4 + d + 1 : Nat) : Int) * (10 * q ^ 3)) :=
      Int.mul_lt_mul_of_pos_left (Int.lt_of_lt_of_le hshrink h5le) hRpos
    have hRHS :
        factInt (4 + (d + 1)) * q ^ 6 * (10 * q ^ 3) ^ (4 + (d + 1))
          = (factInt (4 + d) * q ^ 6 * (10 * q ^ 3) ^ (4 + d)) * (((4 + d + 1 : Nat) : Int) * (10 * q ^ 3)) := by
      rw [hfstep, hQstep]
      exact mul_reassoc_rhs _ _ _ _ _
    rw [hLHS, hRHS]
    exact Int.lt_trans hstep1 hstep2

/-! ## 6. Universal Quadratic Positivity for ALL `q >= 28` and ALL `n = 6 + m >= 6` -/

/-- Construct `C2_poly, C1_poly, C0_poly` DIRECTLY inside Lean from the raw polynomial
    majorants `b2_P, B_P, G2_P, G3_P, gl3_P` (representing `12000 * q^19 * c_i(1/q)`). -/
def b2_P : List Int := [3, 2, 1, 1]       -- q^5 * b2(1/q)
def B_P  : List Int := [8, 4, 2, 1]       -- q^5 * B(1/q)
def G2_P : List Int := [2, -1, 1]         -- 2 q^4 * G2(1/q)
def G3_P : List Int := [2]                -- 5 q^3 * G3(1/q)
def qPow (k : Nat) : List Int := polyPow [0, 1] k

def J1_scaled : List Int :=
  polyAdd (polyScale 12000 (polyMul (qPow 10) B_P))
    (polyAdd (polyScale 6000 (polyMul (qPow 10) G2_P))
             (polyScale 2400 (polyMul (qPow 11) G3_P)))

def J2_m0_scaled : List Int :=
  polyAdd (polyScale 12000 (polyMul (polyMul (qPow 5) [-1, 1]) (polyMul b2_P B_P)))
    (polyAdd (polyScale 6000 (polyMul (polyMul (qPow 5) [-1, 1]) (polyMul B_P B_P)))
             (polyScale 6000 (polyMul (qPow 6) (polyMul B_P G2_P))))

def J2_m1_scaled : List Int :=
  polyAdd (polyScale 6000 (polyMul (polyMul (qPow 5) [-1, 1]) (polyMul B_P B_P)))
    (polyAdd (polyScale 3000 (polyMul (qPow 6) (polyMul B_P G2_P)))
      (polyAdd (polyScale 750 (polyMul (qPow 6) (polyMul G2_P G2_P)))
        (polyAdd (polyScale 2400 (polyMul (qPow 7) (polyMul B_P G3_P)))
          (polyAdd (polyScale 600 (polyMul (qPow 7) (polyMul G2_P G3_P)))
                   (polyScale 240 (polyMul (qPow 8) (polyMul G3_P G3_P)))))))

def T300_base_scaled : List Int :=
  polyScale 1000 (polyMul (polyMul [-1, 1] [-2, 1]) (polyPow B_P 3))

def T210_m2_scaled : List Int :=
  polyScale 750 (polyMul (polyMul [0, 1] [-1, 1]) (polyMul (polyMul B_P B_P) G2_P))

def S10_P : List Int :=
  polyAdd (polyScale 10 B_P) (polyAdd (polyScale 5 G2_P) (polyScale 2 (polyMul [0, 1] G3_P)))

def Trest_m2_scaled : List Int :=
  polyMul (qPow 2)
    (polySub
      (polySub (polyPow S10_P 3) (polyPow (polyScale 10 B_P) 3))
      (polyScale 1500 (polyMul (polyMul B_P B_P) G2_P)))

def LHS_m0 : List Int := polyMul gl3_P (polyAdd J1_scaled (polyAdd J2_m0_scaled (polyScale 2 T300_base_scaled)))
def LHS_m1 : List Int := polyMul gl3_P (polyAdd J2_m1_scaled (polyScale 3 T300_base_scaled))
def LHS_m2 : List Int := polyMul gl3_P (polyAdd T300_base_scaled (polyAdd T210_m2_scaled Trest_m2_scaled))

def RHS_m0 : List Int :=
  polyAdd (polyScale 12000 (qPow 19))
    (polyAdd (polyScale 36000 (qPow 18)) (polyScale 45000 (qPow 17)))
def RHS_m1 : List Int :=
  polyAdd (polyScale 6000 (qPow 18)) (polyScale 16500 (qPow 17))
def RHS_m2 : List Int :=
  polyScale 1500 (qPow 17)

/-- Exact integer polynomials `C2_poly, C1_poly, C0_poly` representing `12000 q^19 c_i(1/q)`. -/
def C2_poly : List Int := polyTrim (polySub RHS_m2 LHS_m2)
def C1_poly : List Int := polyTrim (polySub RHS_m1 LHS_m1)
def C0_poly : List Int := polyTrim (polySub RHS_m0 LHS_m0)

/-- Exact negative-discriminant certificate polynomial `4 C2 C0 - C1^2`. -/
def disc_poly : List Int :=
  polyTrim (polySub (polyScale 4 (polyMul C2_poly C0_poly)) (polyMul C1_poly C1_poly))

set_option maxRecDepth 8000 in
theorem quad_c2_pos (q : Int) (hq : 28 <= q) :
    0 < evalPoly C2_poly q := by
  exact evalPoly_pos_ge C2_poly 28 q hq (by decide)

set_option maxRecDepth 8000 in
theorem quad_disc_pos (q : Int) (hq : 28 <= q) :
    0 < 4 * evalPoly C2_poly q * evalPoly C0_poly q - evalPoly C1_poly q * evalPoly C1_poly q := by
  have h := evalPoly_pos_ge disc_poly 28 q hq (by decide)
  have hdef : evalPoly disc_poly q =
      4 * evalPoly C2_poly q * evalPoly C0_poly q - evalPoly C1_poly q * evalPoly C1_poly q := by
    simp only [disc_poly, evalPoly_trim, evalPoly_sub, evalPoly_scale, evalPoly_mul]
    rw [Int.mul_assoc]
  rw [hdef] at h
  exact h

private theorem quad_complete_square (a b c m : Int) :
    4 * a * (a * m * m + b * m + c) = (2 * a * m + b) * (2 * a * m + b) + (4 * a * c - b * b) := by
  rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : 2 * a * m * (2 * a * m) = 4 * a * (a * m * m) := by
    rw [Int.mul_assoc (2 * a) m (2 * a * m), ← Int.mul_assoc m (2 * a) m, Int.mul_comm m (2 * a)]
    rw [Int.mul_assoc (2 * a) m m, ← Int.mul_assoc (2 * a) (2 * a) (m * m)]
    have t2 : (2 * a) * (2 * a) = 4 * a * a := by
      rw [Int.mul_assoc 2 a (2 * a), ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc 2 a a, ← Int.mul_assoc 2 2 (a * a)]
      have t4 : (2 : Int) * 2 = 4 := by decide
      rw [t4, ← Int.mul_assoc 4 a a]
    rw [t2, Int.mul_assoc (4 * a) a (m * m), ← Int.mul_assoc a m m]
  have h2 : 2 * a * m * b = 2 * a * (b * m) := by
    rw [Int.mul_assoc (2 * a) m b, Int.mul_comm m b]
  have h3 : b * (2 * a * m) = 2 * a * (b * m) := by
    rw [Int.mul_comm b (2 * a * m), h2]
  have h4 : 4 * a * (b * m) = 2 * a * (b * m) + 2 * a * (b * m) := by
    have : (4 : Int) * a = 2 * a + 2 * a := by omega
    rw [this, Int.add_mul]
  rw [h1, h2, h3, h4]
  omega

/-- Universal positivity of the combined `j in {1,2,3}` gap quadratic for ALL `q >= 28`
    and ALL `m : Int` (in particular all `n = 6 + m >= 6`):
    `C2(q) m^2 + C1(q) m + C0(q) > 0`. -/
theorem quad_all_n_ge_6_pos (q m : Int) (hq : 28 <= q) :
    0 < evalPoly C2_poly q * m * m + evalPoly C1_poly q * m + evalPoly C0_poly q := by
  have ha : 0 < evalPoly C2_poly q := quad_c2_pos q hq
  have hd : 0 < 4 * evalPoly C2_poly q * evalPoly C0_poly q - evalPoly C1_poly q * evalPoly C1_poly q :=
    quad_disc_pos q hq
  have hsq : 0 <= (2 * evalPoly C2_poly q * m + evalPoly C1_poly q) *
                  (2 * evalPoly C2_poly q * m + evalPoly C1_poly q) :=
    sq_nonneg _
  have hid := quad_complete_square (evalPoly C2_poly q) (evalPoly C1_poly q) (evalPoly C0_poly q) m
  have h4pos : 0 < 4 * evalPoly C2_poly q *
      (evalPoly C2_poly q * m * m + evalPoly C1_poly q * m + evalPoly C0_poly q) := by omega
  if hpos : 0 < evalPoly C2_poly q * m * m + evalPoly C1_poly q * m + evalPoly C0_poly q then
    exact hpos
  else
    have hle' : evalPoly C2_poly q * m * m + evalPoly C1_poly q * m + evalPoly C0_poly q <= 0 := by omega
    have h4le : 4 * evalPoly C2_poly q *
        (evalPoly C2_poly q * m * m + evalPoly C1_poly q * m + evalPoly C0_poly q) <= 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle'
    omega

end GlasbyPraeger
