import Mathlib

/-!
# Induced jump maps of the parabolic generators `A = [[2,-1],[1,0]]` and `C = [[1,2],[0,1]]`

This file formalizes the algebraic and real-analytic core of the Round-28/29
induced jump operator for the parabolic submonoid `{A,C}*`:

1. `MA`, `MC` are the integer matrices of `A` and `C`, and `NA = MA - 1`,
   `NC = MC - 1` are the nilpotent parts.  Both are square-zero
   (`NA_sq`, `NC_sq`).
2. `MA_pow` and `MC_pow` prove by induction the binomial/unipotent formulas
   `M_A^k = I + k N_A`, `M_C^k = I + k N_C` for every `k : ℕ`; the explicit
   entry forms are `MA_pow_explicit` and `MC_pow_explicit`:
   `M_A^k = [[k+1, -k], [k, 1-k]]`, `M_C^k = [[1, 2k], [0, 1]]`.
3. `MA_pow_modEq` and `MC_pow_modEq` prove the entrywise congruence
   `M_A^p ≡ 1 [ZMOD p]`, `M_C^p ≡ 1 [ZMOD p]` for every `p : ℕ`
   (the statement `a ≡ b [ZMOD n]` is Mathlib's `Int.ModEq`, i.e. `n ∣ b - a`;
   for `p = 0` this is literally equality and still holds).
4. `gA k x = 1 - (1-x)/(1+k(1-x))` and `gC k x = x/(1+2kx)` are the induced
   Möbius jump maps on `ℝ`.  `hasDerivAt_gA`, `hasDerivAt_gC`, `deriv_gA`,
   `deriv_gC` give the exact derivatives `(1+k(1-x))^{-2}` and `(1+2kx)^{-2}`
   wherever the denominators are nonzero (in particular on `[0,1]` for all
   `k : ℕ`, via `hasDerivAt_gA_Icc` / `hasDerivAt_gC_Icc`).
5. Uniform hyperbolicity on the two blocks:
   * `deriv_gA_le` / `gA_mem_Icc`: for `k ≥ 1` and `x ∈ [0, 1/3]`,
     `0 < deriv (gA k) x ≤ 9/25` and `gA k x ∈ [1/2, 1]`;
   * `deriv_gC_le` / `gC_mem_Icc`: for `k ≥ 1` and `y ∈ [1/2, 1]`,
     `0 < deriv (gC k) y ≤ 1/4` and `gC k y ∈ [0, 1/3]`.

The bounds are sharp at `k = 1`: `deriv (gA 1) (1/3) = 9/25` and
`deriv (gC 1) (1/2) = 1/4` (`deriv_gA_one_sharp`, `deriv_gC_one_sharp`).
No false inequality is needed; the endpoints were checked explicitly.
-/

namespace BerggrenZeta.InducedJumpMap

open Matrix

/-- The type of integer `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- `M_A = [[2,-1],[1,0]]`. -/
def MA : M2 := !![2, -1; 1, 0]

/-- `M_C = [[1,2],[0,1]]`. -/
def MC : M2 := !![1, 2; 0, 1]

/-- `N_A = M_A - I = [[1,-1],[1,-1]]`. -/
def NA : M2 := !![1, -1; 1, -1]

/-- `N_C = M_C - I = [[0,2],[0,0]]`. -/
def NC : M2 := !![0, 2; 0, 0]

/-! ## Nilpotence of the nilpotent parts -/

lemma NA_eq_sub_one : NA = MA - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NA, MA]

lemma NC_eq_sub_one : NC = MC - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NC, MC]

lemma NA_sq : NA * NA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NA, Matrix.mul_apply, Fin.sum_univ_two]

lemma NC_sq : NC * NC = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NC, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Powers: `M^k = I + k N` -/

/-- `M_A^k = I + k • N_A` for every `k : ℕ`. -/
theorem MA_pow (k : ℕ) : MA ^ k = 1 + (k : ℤ) • NA := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [MA, NA, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring

/-- `M_C^k = I + k • N_C` for every `k : ℕ`. -/
theorem MC_pow (k : ℕ) : MC ^ k = 1 + (k : ℤ) • NC := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [MC, NC, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring

/-- Explicit entries of `M_A^k`: `[[k+1, -k], [k, 1-k]]`. -/
theorem MA_pow_explicit (k : ℕ) :
    MA ^ k = !![(k : ℤ) + 1, -(k : ℤ); (k : ℤ), 1 - (k : ℤ)] := by
  rw [MA_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NA]
  all_goals ring

/-- Explicit entries of `M_C^k`: `[[1, 2k], [0, 1]]`. -/
theorem MC_pow_explicit (k : ℕ) :
    MC ^ k = !![1, 2 * (k : ℤ); 0, 1] := by
  rw [MC_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NC]
  all_goals ring

/-! ## `p`-periodicity modulo `p` -/

/-- Entrywise congruence `M_A^p ≡ 1 [ZMOD p]` for every `p : ℕ`.
For `p = 0`, `Int.ModEq _ _ 0` is equality and `M_A^0 = 1`, so the
statement holds uniformly. -/
lemma one_eq_explicit : (1 : M2) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise congruence `M_A^p ≡ 1 [ZMOD p]` for every `p : ℕ`.
For `p = 0`, `Int.ModEq _ _ 0` is equality and `M_A^0 = 1`, so the
statement holds uniformly. -/
theorem MA_pow_modEq (p : ℕ) (i j : Fin 2) :
    (MA ^ p) i j ≡ (1 : M2) i j [ZMOD (p : ℤ)] := by
  rw [MA_pow_explicit, one_eq_explicit]
  fin_cases i <;> fin_cases j <;> simp
  simpa using (Int.modulus_modEq_zero (n := (p : ℤ))).neg

/-- Entrywise congruence `M_C^p ≡ 1 [ZMOD p]` for every `p : ℕ`. -/
theorem MC_pow_modEq (p : ℕ) (i j : Fin 2) :
    (MC ^ p) i j ≡ (1 : M2) i j [ZMOD (p : ℤ)] := by
  rw [MC_pow_explicit, one_eq_explicit]
  fin_cases i <;> fin_cases j <;> simp
  rw [Int.modEq_iff_dvd]
  exact ⟨-2, by ring⟩

/-! ## The induced Möbius jump maps on `ℝ` -/

/-- `g_A^{(k)}(x) = 1 - (1-x)/(1 + k(1-x))`. -/
noncomputable def gA (k : ℕ) (x : ℝ) : ℝ :=
  1 - (1 - x) / (1 + (k : ℝ) * (1 - x))

/-- `g_C^{(k)}(x) = x / (1 + 2kx)`. -/
noncomputable def gC (k : ℕ) (x : ℝ) : ℝ :=
  x / (1 + 2 * (k : ℝ) * x)

/-- The derivative value of `gA k`, written as `(1 + k(1-x))^{-2}`. -/
noncomputable def dA (k : ℕ) (x : ℝ) : ℝ :=
  ((1 + (k : ℝ) * (1 - x)) ^ 2)⁻¹

/-- The derivative value of `gC k`, written as `(1 + 2kx)^{-2}`. -/
noncomputable def dC (k : ℕ) (x : ℝ) : ℝ :=
  ((1 + 2 * (k : ℝ) * x) ^ 2)⁻¹

/-- Exact derivative of `gA k` at any point with `1 + k(1-x) ≠ 0`. -/
theorem hasDerivAt_gA (k : ℕ) {x : ℝ} (hx : 1 + (k : ℝ) * (1 - x) ≠ 0) :
    HasDerivAt (gA k) (dA k x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + (k : ℝ) * (1 - y)) (-(k : ℝ)) x := by
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 := h1.const_mul (k : ℝ)
    have h3 := h2.const_add (1 : ℝ)
    convert h3 using 1
    ring
  have hnum : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hquot := hnum.div hlin hx
  have hgA : HasDerivAt (gA k)
      (0 - ((-1 * (1 + (k : ℝ) * (1 - x)) -
        (1 - x) * (-(k : ℝ))) / (1 + (k : ℝ) * (1 - x)) ^ 2)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hquot
  convert hgA using 1
  unfold dA
  field_simp
  ring

/-- Exact derivative of `gC k` at any point with `1 + 2kx ≠ 0`. -/
theorem hasDerivAt_gC (k : ℕ) {x : ℝ} (hx : 1 + 2 * (k : ℝ) * x ≠ 0) :
    HasDerivAt (gC k) (dC k x) x := by
  have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * (k : ℝ) * y) (2 * (k : ℝ)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := hasDerivAt_id x
    have h2 := h1.const_mul (2 * (k : ℝ))
    have h3 := h2.const_add (1 : ℝ)
    convert h3 using 1
    ring
  have hid : HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := hasDerivAt_id x
  have hquot := hid.div hlin hx
  have hgC : HasDerivAt (gC k)
      ((1 * (1 + 2 * (k : ℝ) * x) - x * (2 * (k : ℝ))) /
        (1 + 2 * (k : ℝ) * x) ^ 2) x := hquot
  convert hgC using 1
  unfold dC
  field_simp
  ring

/-- Denominators are positive on `[0,1]`, so the `gA` derivative formula holds
there for every `k : ℕ`. -/
lemma hasDerivAt_gA_Icc (k : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (gA k) (dA k x) x := by
  apply hasDerivAt_gA
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Denominators are positive on `[0,1]`, so the `gC` derivative formula holds
there for every `k : ℕ`. -/
lemma hasDerivAt_gC_Icc (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    HasDerivAt (gC k) (dC k x) x := by
  apply hasDerivAt_gC
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- `deriv (gA k) x = (1 + k(1-x))^{-2}` whenever the denominator is nonzero. -/
theorem deriv_gA (k : ℕ) {x : ℝ} (hx : 1 + (k : ℝ) * (1 - x) ≠ 0) :
    deriv (gA k) x = dA k x :=
  (hasDerivAt_gA k hx).deriv

/-- `deriv (gC k) x = (1 + 2kx)^{-2}` whenever the denominator is nonzero. -/
theorem deriv_gC (k : ℕ) {x : ℝ} (hx : 1 + 2 * (k : ℝ) * x ≠ 0) :
    deriv (gC k) x = dC k x :=
  (hasDerivAt_gC k hx).deriv

/-- On `[0,1]`, `deriv (gA k) x = (1 + k(1-x))^{-2}` for every `k : ℕ`. -/
theorem deriv_gA_Icc (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    deriv (gA k) x = ((1 + (k : ℝ) * (1 - x)) ^ 2)⁻¹ :=
  (hasDerivAt_gA_Icc k hx0 hx1).deriv

/-- On `[0,1]`, `deriv (gC k) x = (1 + 2kx)^{-2}` for every `k : ℕ`. -/
theorem deriv_gC_Icc (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    deriv (gC k) x = ((1 + 2 * (k : ℝ) * x) ^ 2)⁻¹ :=
  (hasDerivAt_gC_Icc k hx0 hx1).deriv

/-! ## Uniform hyperbolicity on the two blocks -/

/-- On `[0, 1/3]` and for `k ≥ 1`, `deriv (gA k) x = (1+k(1-x))^{-2} ≤ 9/25`. -/
theorem deriv_gA_le (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    deriv (gA k) x ≤ 9 / 25 := by
  rw [deriv_gA_Icc k hx0 (by linarith)]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (5 / 3 : ℝ) ≤ 1 + (k : ℝ) * (1 - x) := by nlinarith
  have hden_pos : (0 : ℝ) < 5 / 3 := by norm_num
  have hsq : (5 / 3 : ℝ) ^ 2 ≤ (1 + (k : ℝ) * (1 - x)) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hden_pos) hden 2
  have hden_pos : (0 : ℝ) < 1 + (k : ℝ) * (1 - x) := by linarith
  have hinv : ((1 + (k : ℝ) * (1 - x)) ^ 2)⁻¹ ≤ ((5 / 3 : ℝ) ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos hden_pos 2) (by norm_num)]
    exact hsq
  calc
    ((1 + (k : ℝ) * (1 - x)) ^ 2)⁻¹ ≤ ((5 / 3 : ℝ) ^ 2)⁻¹ := hinv
    _ = 9 / 25 := by norm_num

/-- On `[1/2, 1]` and for `k ≥ 1`, `deriv (gC k) y = (1+2ky)^{-2} ≤ 1/4`. -/
theorem deriv_gC_le (k : ℕ) (hk : 1 ≤ k) {y : ℝ}
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    deriv (gC k) y ≤ 1 / 4 := by
  rw [deriv_gC_Icc k (by linarith) hy1]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (2 : ℝ) ≤ 1 + 2 * (k : ℝ) * y := by nlinarith
  have hsq : (2 : ℝ) ^ 2 ≤ (1 + 2 * (k : ℝ) * y) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hden 2
  have hden_pos : (0 : ℝ) < 1 + 2 * (k : ℝ) * y := by linarith
  have hinv : ((1 + 2 * (k : ℝ) * y) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos hden_pos 2) (by norm_num)]
    exact hsq
  calc
    ((1 + 2 * (k : ℝ) * y) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ 2)⁻¹ := hinv
    _ = 1 / 4 := by norm_num

/-- The derivative of `gA k` is positive on `[0,1]`. -/
theorem deriv_gA_pos (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < deriv (gA k) x := by
  rw [deriv_gA_Icc k hx0 hx1]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : 0 < 1 + (k : ℝ) * (1 - x) := by nlinarith
  positivity

/-- The derivative of `gC k` is positive on `[0,1]`. -/
theorem deriv_gC_pos (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < deriv (gC k) x := by
  rw [deriv_gC_Icc k hx0 hx1]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : 0 < 1 + 2 * (k : ℝ) * x := by nlinarith
  positivity

/-- On `[0, 1/3]` and for `k ≥ 1`, `g_A^{(k)}(x) ∈ [1/2, 1]`. -/
theorem gA_mem_Icc (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    1 / 2 ≤ gA k x ∧ gA k x ≤ 1 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < 1 + (k : ℝ) * (1 - x) := by nlinarith
  have hq_le : (1 - x) / (1 + (k : ℝ) * (1 - x)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden_pos]
    have hkey : (0 : ℝ) ≤ x + ((k : ℝ) - 1) * (1 - x) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have hx : (0 : ℝ) ≤ 1 - x := by linarith
      nlinarith [mul_nonneg hk0 hx]
    nlinarith
  constructor
  · unfold gA
    linarith
  · unfold gA
    have h1 : (0 : ℝ) ≤ (1 - x) / (1 + (k : ℝ) * (1 - x)) :=
      div_nonneg (by linarith) (le_of_lt hden_pos)
    linarith

/-- On `[1/2, 1]` and for `k ≥ 1`, `g_C^{(k)}(y) ∈ [0, 1/3]`. -/
theorem gC_mem_Icc (k : ℕ) (hk : 1 ≤ k) {y : ℝ}
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ gC k y ∧ gC k y ≤ 1 / 3 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < 1 + 2 * (k : ℝ) * y := by nlinarith
  constructor
  · unfold gC
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  · unfold gC
    rw [div_le_iff₀ hden_pos]
    nlinarith

/-- Sharpness at `k = 1, x = 1/3`: `deriv (gA 1) (1/3) = 9/25`. -/
theorem deriv_gA_one_sharp : deriv (gA 1) (1 / 3) = 9 / 25 := by
  rw [deriv_gA_Icc 1 (by norm_num) (by norm_num)]
  norm_num

/-- Sharpness at `k = 1, y = 1/2`: `deriv (gC 1) (1/2) = 1/4`. -/
theorem deriv_gC_one_sharp : deriv (gC 1) (1 / 2) = 1 / 4 := by
  rw [deriv_gC_Icc 1 (by norm_num) (by norm_num)]
  norm_num

/-- `g_A^{(k)}(0) = k/(1+k) ≥ 1/2` for `k ≥ 1`. -/
theorem gA_zero (k : ℕ) : gA k 0 = (k : ℝ) / (1 + (k : ℝ)) := by
  unfold gA
  have h : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `g_A^{(k)}(1/3) = 1 - 2/(3+2k)`. -/
theorem gA_one_third (k : ℕ) : gA k (1 / 3) = 1 - 2 / (3 + 2 * (k : ℝ)) := by
  unfold gA
  have h : (1 : ℝ) + (k : ℝ) * (1 - 1 / 3) ≠ 0 := by positivity
  field_simp
  ring

/-- `g_C^{(k)}(1/2) = 1/(2(1+k))`. -/
theorem gC_half (k : ℕ) : gC k (1 / 2) = 1 / (2 * (1 + (k : ℝ))) := by
  unfold gC
  have h : (1 : ℝ) + 2 * (k : ℝ) * (1 / 2) ≠ 0 := by positivity
  field_simp

/-- `g_C^{(k)}(1) = 1/(1+2k)`. -/
theorem gC_one (k : ℕ) : gC k 1 = 1 / (1 + 2 * (k : ℝ)) := by
  unfold gC
  have h : (1 : ℝ) + 2 * (k : ℝ) * 1 ≠ 0 := by positivity
  field_simp

end BerggrenZeta.InducedJumpMap
