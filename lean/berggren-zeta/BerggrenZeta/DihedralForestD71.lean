import Mathlib

/-!
# `D = -71` dihedral class-group coefficient / character model

For `K = Q(sqrt(-71))` the class group is cyclic of order seven and the
reduced primitive positive-definite forms of discriminant `-71` are

* `Q1(x,y) = x^2 + x y + 18 y^2`,
* `Q2⁺(x,y) = 2 x^2 + x y + 9 y^2`,
* `Q2⁻(x,y) = 2 x^2 - x y + 9 y^2`,
* `Q3⁺(x,y) = 3 x^2 + x y + 6 y^2`,
* `Q3⁻(x,y) = 3 x^2 - x y + 6 y^2`,
* `Q4⁺(x,y) = 4 x^2 + 3 x y + 5 y^2`,
* `Q4⁻(x,y) = 4 x^2 - 3 x y + 5 y^2`.

This module formalizes the unconditional finite/algebraic part of the
Round-29/30 `D = -71` class-character decomposition:

1. Norm-preserving reflection bijections `Q2⁺(x,y) = Q2⁻(x,-y)`,
   `Q3⁺(x,y) = Q3⁻(x,-y)` and `Q4⁺(x,y) = Q4⁻(x,-y)`, and the resulting
   equalities of representation counts (`repCount`, `primRepCount`) and
   formal coefficient sequences (`formalZ`, `primFormalZ`).
2. The exact real heptagonal pole-residue cancellation
   `1 + 2 cos(2πj/7) + 2 cos(4πj/7) + 2 cos(6πj/7) = 0` for `j ∈ {1,2,3}`,
   proved from the primitive seventh root of unity `ζ₇ = exp(2πi/7)` and the
   geometric sum `∑_{k=0}^6 ζ₇^{jk} = 0`.
3. Finite `C_7` character algebra: for `w` satisfying
   `w^6 + w^5 + w^4 + w^3 + w^2 + w + 1 = 0`, the character values
   `(1, w, w^2, w^3, w^4, w^5, w^6)` have zero sum and zero square sum,
   `w^7 = 1`, and the symmetric character combination reduces to the real
   cosine weights.

Not formalized here (honest analytic gap): convergence of the infinite
Epstein series `Z_{Qj}(s) = sum_{(x,y) != 0} Q_j(x,y)^(-s)`, the common
residue `2*pi/sqrt(71)`, the identification of the three conjugate
combinations with the weight-one newforms of level `71` over the real cubic
field `3.3.49.1` (LMFDB orbit `71.1.b.a`), the primitive factor `1/zeta(2s)`,
and any entireness or modularity statement.  Those require analytic number
theory / modular forms beyond this finite algebraic module.  The heptagonal
cosine cancellation is an exact finite trigonometric identity; it is not a
statement about residues of the Epstein zeta functions.
-/

namespace BerggrenZeta.DihedralForestD71

open scoped BigOperators

/-! ## The seven reduced forms and reflection symmetries -/

/-- Reduced primitive form `[1,1,18]` of discriminant `-71`. -/
def Q1 (x y : ℤ) : ℤ := x ^ 2 + x * y + 18 * y ^ 2

/-- Reduced primitive form `[2,1,9]` of discriminant `-71`. -/
def Q2p (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 9 * y ^ 2

/-- Reduced primitive form `[2,-1,9]` of discriminant `-71`. -/
def Q2m (x y : ℤ) : ℤ := 2 * x ^ 2 - x * y + 9 * y ^ 2

/-- Reduced primitive form `[3,1,6]` of discriminant `-71`. -/
def Q3p (x y : ℤ) : ℤ := 3 * x ^ 2 + x * y + 6 * y ^ 2

/-- Reduced primitive form `[3,-1,6]` of discriminant `-71`. -/
def Q3m (x y : ℤ) : ℤ := 3 * x ^ 2 - x * y + 6 * y ^ 2

/-- Reduced primitive form `[4,3,5]` of discriminant `-71`. -/
def Q4p (x y : ℤ) : ℤ := 4 * x ^ 2 + 3 * x * y + 5 * y ^ 2

/-- Reduced primitive form `[4,-3,5]` of discriminant `-71`. -/
def Q4m (x y : ℤ) : ℤ := 4 * x ^ 2 - 3 * x * y + 5 * y ^ 2

/-! ### Discriminants -/

/-- Discriminant `b^2 - 4ac` of a binary form `a x^2 + b x y + c y^2`. -/
def disc (a b c : ℤ) : ℤ := b ^ 2 - 4 * a * c

lemma disc_Q1 : disc 1 1 18 = -71 := by norm_num [disc]
lemma disc_Q2p : disc 2 1 9 = -71 := by norm_num [disc]
lemma disc_Q2m : disc 2 (-1) 9 = -71 := by norm_num [disc]
lemma disc_Q3p : disc 3 1 6 = -71 := by norm_num [disc]
lemma disc_Q3m : disc 3 (-1) 6 = -71 := by norm_num [disc]
lemma disc_Q4p : disc 4 3 5 = -71 := by norm_num [disc]
lemma disc_Q4m : disc 4 (-3) 5 = -71 := by norm_num [disc]

/-! ### Reflection symmetries -/

lemma Q2p_eq_Q2m_neg_y (x y : ℤ) : Q2p x y = Q2m x (-y) := by
  unfold Q2p Q2m
  ring

lemma Q2p_neg_y_eq_Q2m (x y : ℤ) : Q2p x (-y) = Q2m x y := by
  unfold Q2p Q2m
  ring

lemma Q2m_eq_Q2p_neg_y (x y : ℤ) : Q2m x y = Q2p x (-y) := by
  unfold Q2p Q2m
  ring

lemma Q3p_eq_Q3m_neg_y (x y : ℤ) : Q3p x y = Q3m x (-y) := by
  unfold Q3p Q3m
  ring

lemma Q3p_neg_y_eq_Q3m (x y : ℤ) : Q3p x (-y) = Q3m x y := by
  unfold Q3p Q3m
  ring

lemma Q3m_eq_Q3p_neg_y (x y : ℤ) : Q3m x y = Q3p x (-y) := by
  unfold Q3p Q3m
  ring

lemma Q4p_eq_Q4m_neg_y (x y : ℤ) : Q4p x y = Q4m x (-y) := by
  unfold Q4p Q4m
  ring

lemma Q4p_neg_y_eq_Q4m (x y : ℤ) : Q4p x (-y) = Q4m x y := by
  unfold Q4p Q4m
  ring

lemma Q4m_eq_Q4p_neg_y (x y : ℤ) : Q4m x y = Q4p x (-y) := by
  unfold Q4p Q4m
  ring

/-! ## Representation-count coefficients -/

/-- Coefficient sequence of the Epstein series: number of integer pairs
representing `n` by the binary quadratic form `Q`. -/
noncomputable def repCount (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // Q p.1 p.2 = (n : ℤ)}

/-- Primitive representation number coefficient. -/
noncomputable def primRepCount (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // Q p.1 p.2 = (n : ℤ) ∧
    Nat.Coprime p.1.natAbs p.2.natAbs}

/-- Bijection of representation subtypes induced by `(x,y) ↦ (x,-y)`. -/
noncomputable def repEquivQ2m (n : ℕ) :
    {p : ℤ × ℤ // Q2p p.1 p.2 = (n : ℤ)} ≃
      {p : ℤ × ℤ // Q2m p.1 p.2 = (n : ℤ)} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    rw [← Q2p_eq_Q2m_neg_y]
    exact p.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    rw [Q2p_neg_y_eq_Q2m]
    exact p.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma repCount_Q2p_eq_Q2m (n : ℕ) : repCount Q2p n = repCount Q2m n :=
  Nat.card_congr (repEquivQ2m n)

noncomputable def primRepEquivQ2m (n : ℕ) :
    {p : ℤ × ℤ // Q2p p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} ≃
    {p : ℤ × ℤ // Q2m p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [← Q2p_eq_Q2m_neg_y]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [Q2p_neg_y_eq_Q2m]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma primRepCount_Q2p_eq_Q2m (n : ℕ) :
    primRepCount Q2p n = primRepCount Q2m n :=
  Nat.card_congr (primRepEquivQ2m n)

noncomputable def repEquivQ3m (n : ℕ) :
    {p : ℤ × ℤ // Q3p p.1 p.2 = (n : ℤ)} ≃
      {p : ℤ × ℤ // Q3m p.1 p.2 = (n : ℤ)} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    rw [← Q3p_eq_Q3m_neg_y]
    exact p.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    rw [Q3p_neg_y_eq_Q3m]
    exact p.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma repCount_Q3p_eq_Q3m (n : ℕ) : repCount Q3p n = repCount Q3m n :=
  Nat.card_congr (repEquivQ3m n)

noncomputable def primRepEquivQ3m (n : ℕ) :
    {p : ℤ × ℤ // Q3p p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} ≃
    {p : ℤ × ℤ // Q3m p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [← Q3p_eq_Q3m_neg_y]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [Q3p_neg_y_eq_Q3m]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma primRepCount_Q3p_eq_Q3m (n : ℕ) :
    primRepCount Q3p n = primRepCount Q3m n :=
  Nat.card_congr (primRepEquivQ3m n)

noncomputable def repEquivQ4m (n : ℕ) :
    {p : ℤ × ℤ // Q4p p.1 p.2 = (n : ℤ)} ≃
      {p : ℤ × ℤ // Q4m p.1 p.2 = (n : ℤ)} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    rw [← Q4p_eq_Q4m_neg_y]
    exact p.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    rw [Q4p_neg_y_eq_Q4m]
    exact p.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma repCount_Q4p_eq_Q4m (n : ℕ) : repCount Q4p n = repCount Q4m n :=
  Nat.card_congr (repEquivQ4m n)

noncomputable def primRepEquivQ4m (n : ℕ) :
    {p : ℤ × ℤ // Q4p p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} ≃
    {p : ℤ × ℤ // Q4m p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [← Q4p_eq_Q4m_neg_y]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [Q4p_neg_y_eq_Q4m]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

lemma primRepCount_Q4p_eq_Q4m (n : ℕ) :
    primRepCount Q4p n = primRepCount Q4m n :=
  Nat.card_congr (primRepEquivQ4m n)

/-! ## Formal coefficient sequences -/

/-- Formal coefficient sequence `r_Q(n)` over `ℚ`. -/
noncomputable def formalZ (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℚ :=
  (repCount Q n : ℚ)

lemma formalZ_Q2p_eq_Q2m : formalZ Q2p = formalZ Q2m := by
  funext n
  unfold formalZ
  rw [repCount_Q2p_eq_Q2m]

lemma formalZ_Q3p_eq_Q3m : formalZ Q3p = formalZ Q3m := by
  funext n
  unfold formalZ
  rw [repCount_Q3p_eq_Q3m]

lemma formalZ_Q4p_eq_Q4m : formalZ Q4p = formalZ Q4m := by
  funext n
  unfold formalZ
  rw [repCount_Q4p_eq_Q4m]

/-- Primitive formal coefficient sequence. -/
noncomputable def primFormalZ (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℚ :=
  (primRepCount Q n : ℚ)

lemma primFormalZ_Q2p_eq_Q2m : primFormalZ Q2p = primFormalZ Q2m := by
  funext n
  unfold primFormalZ
  rw [primRepCount_Q2p_eq_Q2m]

lemma primFormalZ_Q3p_eq_Q3m : primFormalZ Q3p = primFormalZ Q3m := by
  funext n
  unfold primFormalZ
  rw [primRepCount_Q3p_eq_Q3m]

lemma primFormalZ_Q4p_eq_Q4m : primFormalZ Q4p = primFormalZ Q4m := by
  funext n
  unfold primFormalZ
  rw [primRepCount_Q4p_eq_Q4m]

/-! ## Primitive seventh root of unity and the heptagonal cosine identity -/

/-- The primitive seventh root of unity `ζ₇ = exp(2πi/7)`. -/
noncomputable def zeta7 : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 7)

lemma zeta7_isPrimitiveRoot : IsPrimitiveRoot zeta7 7 := by
  simpa [zeta7] using Complex.isPrimitiveRoot_exp 7 (by norm_num)

lemma zeta7_pow_seven : zeta7 ^ 7 = 1 :=
  zeta7_isPrimitiveRoot.pow_eq_one

lemma zeta7_ne_one : zeta7 ≠ 1 := by
  intro h
  have h7 : 7 ∣ 1 := (zeta7_isPrimitiveRoot.pow_eq_one_iff_dvd 1).mp (by simpa using h)
  norm_num at h7

/-- Geometric sum `∑_{k=0}^6 ζ₇^k = 0`. -/
lemma zeta7_sum_zero :
    (∑ k ∈ Finset.range 7, zeta7 ^ k) = 0 := by
  rw [geom_sum_eq zeta7_ne_one 7, zeta7_pow_seven, sub_self, zero_div]

/-- For `j` not divisible by `7`, `∑_{k=0}^6 (ζ₇^j)^k = 0`. -/
lemma zeta7_pow_sum_zero (j : ℕ) (hj : j % 7 ≠ 0) :
    (∑ k ∈ Finset.range 7, (zeta7 ^ j) ^ k) = 0 := by
  have hpow7 : (zeta7 ^ j) ^ 7 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta7_pow_seven, one_pow]
  have hne : zeta7 ^ j ≠ 1 := by
    intro h
    have hdiv : 7 ∣ j := (zeta7_isPrimitiveRoot.pow_eq_one_iff_dvd j).mp h
    exact hj (Nat.mod_eq_zero_of_dvd hdiv)
  rw [geom_sum_eq hne 7, hpow7, sub_self, zero_div]

/-- Real part of a power of `ζ₇`: `Re(ζ₇^m) = cos(2πm/7)`. -/
lemma zeta7_pow_re (m : ℕ) :
    (zeta7 ^ m).re = Real.cos (2 * Real.pi * (m : ℝ) / 7) := by
  have hx : zeta7 ^ m =
      Complex.exp (((2 * Real.pi * (m : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
    unfold zeta7
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hx, Complex.exp_ofReal_mul_I_re]

/-- Sum of the seven cosine values `∑_{k=0}^6 cos(2πjk/7)` vanishes for
`7 ∤ j`. -/
lemma cos_sum_zero (j : ℕ) (hj : j % 7 ≠ 0) :
    (∑ k ∈ Finset.range 7,
      Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / 7)) = 0 := by
  have h := congrArg Complex.re (zeta7_pow_sum_zero j hj)
  simp only [Complex.re_sum, Complex.zero_re] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_mul, zeta7_pow_re]
  congr 1
  push_cast
  ring

/-- The reflection pairing `cos(2πj(7-k)/7) = cos(2πjk/7)` for `k ≤ 7`. -/
lemma cos_seven_sub (j k : ℕ) (hk : k ≤ 7) :
    Real.cos (2 * Real.pi * (j : ℝ) * ((7 - k : ℕ) : ℝ) / 7) =
      Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / 7) := by
  have hcast : ((7 - k : ℕ) : ℝ) = (7 : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk]
    norm_num
  have harg : 2 * Real.pi * (j : ℝ) * ((7 - k : ℕ) : ℝ) / 7 =
      (j : ℝ) * (2 * Real.pi) - 2 * Real.pi * (j : ℝ) * (k : ℝ) / 7 := by
    rw [hcast]
    field_simp
  rw [harg, Real.cos_nat_mul_two_pi_sub]

/-- General heptagonal pole-residue cosine cancellation for `7 ∤ j`:
`1 + 2 cos(2πj/7) + 2 cos(4πj/7) + 2 cos(6πj/7) = 0`. -/
lemma heptagonal_cancellation_general (j : ℕ) (hj : j % 7 ≠ 0) :
    1 + 2 * Real.cos (2 * Real.pi * (j : ℝ) / 7)
      + 2 * Real.cos (4 * Real.pi * (j : ℝ) / 7)
      + 2 * Real.cos (6 * Real.pi * (j : ℝ) / 7) = 0 := by
  have hsum := cos_sum_zero j hj
  have h6 := cos_seven_sub j 1 (by norm_num)
  have h5 := cos_seven_sub j 2 (by norm_num)
  have hsum' : Real.cos (2 * Real.pi * (j : ℝ) * (0 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (1 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (2 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (3 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (4 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (5 : ℝ) / 7)
      + Real.cos (2 * Real.pi * (j : ℝ) * (6 : ℝ) / 7) = 0 := by
    simpa [Finset.sum_range_succ] using hsum
  have h0 : Real.cos (2 * Real.pi * (j : ℝ) * (0 : ℝ) / 7) = 1 := by norm_num
  have h4 : Real.cos (2 * Real.pi * (j : ℝ) * (4 : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (3 : ℝ) / 7) := by
    have h := cos_seven_sub j 3 (by norm_num)
    simpa using h
  have h5' : Real.cos (2 * Real.pi * (j : ℝ) * (5 : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (2 : ℝ) / 7) := by
    have h := cos_seven_sub j 2 (by norm_num)
    simpa using h
  have h6' : Real.cos (2 * Real.pi * (j : ℝ) * (6 : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (1 : ℝ) / 7) := by
    have h := cos_seven_sub j 1 (by norm_num)
    simpa using h
  rw [h0, h4, h5', h6'] at hsum'
  have e1 : Real.cos (2 * Real.pi * (j : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (1 : ℝ) / 7) := by
    congr 1
    ring
  have e2 : Real.cos (4 * Real.pi * (j : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (2 : ℝ) / 7) := by
    congr 1
    ring
  have e3 : Real.cos (6 * Real.pi * (j : ℝ) / 7)
      = Real.cos (2 * Real.pi * (j : ℝ) * (3 : ℝ) / 7) := by
    congr 1
    ring
  rw [e1, e2, e3]
  linarith

/-- The literal `j = 1` cancellation. -/
lemma heptagonal_cancellation_1 :
    1 + 2 * Real.cos (2 * Real.pi / 7) + 2 * Real.cos (4 * Real.pi / 7)
      + 2 * Real.cos (6 * Real.pi / 7) = 0 := by
  simpa using heptagonal_cancellation_general 1 (by norm_num)

/-- The literal `j = 2` cancellation. -/
lemma heptagonal_cancellation_2 :
    1 + 2 * Real.cos (4 * Real.pi / 7) + 2 * Real.cos (8 * Real.pi / 7)
      + 2 * Real.cos (12 * Real.pi / 7) = 0 := by
  have h := heptagonal_cancellation_general 2 (by norm_num)
  have e1 : 2 * Real.pi * ((2 : ℕ) : ℝ) / 7 = 4 * Real.pi / 7 := by
    norm_num
    ring
  have e2 : 4 * Real.pi * ((2 : ℕ) : ℝ) / 7 = 8 * Real.pi / 7 := by
    norm_num
    ring
  have e3 : 6 * Real.pi * ((2 : ℕ) : ℝ) / 7 = 12 * Real.pi / 7 := by
    norm_num
    ring
  rw [e1, e2, e3] at h
  exact h

/-- The literal `j = 3` cancellation. -/
lemma heptagonal_cancellation_3 :
    1 + 2 * Real.cos (6 * Real.pi / 7) + 2 * Real.cos (12 * Real.pi / 7)
      + 2 * Real.cos (18 * Real.pi / 7) = 0 := by
  have h := heptagonal_cancellation_general 3 (by norm_num)
  have e1 : 2 * Real.pi * ((3 : ℕ) : ℝ) / 7 = 6 * Real.pi / 7 := by
    norm_num
    ring
  have e2 : 4 * Real.pi * ((3 : ℕ) : ℝ) / 7 = 12 * Real.pi / 7 := by
    norm_num
    ring
  have e3 : 6 * Real.pi * ((3 : ℕ) : ℝ) / 7 = 18 * Real.pi / 7 := by
    norm_num
    ring
  rw [e1, e2, e3] at h
  exact h

/-- All three heptagonal cancellations together. -/
lemma heptagonal_cancellation_all :
    (1 + 2 * Real.cos (2 * Real.pi / 7) + 2 * Real.cos (4 * Real.pi / 7)
        + 2 * Real.cos (6 * Real.pi / 7) = 0) ∧
    (1 + 2 * Real.cos (4 * Real.pi / 7) + 2 * Real.cos (8 * Real.pi / 7)
        + 2 * Real.cos (12 * Real.pi / 7) = 0) ∧
    (1 + 2 * Real.cos (6 * Real.pi / 7) + 2 * Real.cos (12 * Real.pi / 7)
        + 2 * Real.cos (18 * Real.pi / 7) = 0) :=
  ⟨heptagonal_cancellation_1, heptagonal_cancellation_2, heptagonal_cancellation_3⟩

/-- The real `D = -71` combination of the four norm-distinct class series,
weighted by the `j = 1` heptagonal cosine character. -/
noncomputable def heptagonalCombination (A0 A1 A2 A3 : ℝ) : ℝ :=
  A0 + 2 * Real.cos (2 * Real.pi / 7) * A1
    + 2 * Real.cos (4 * Real.pi / 7) * A2
    + 2 * Real.cos (6 * Real.pi / 7) * A3

/-- On the diagonal `A0 = A1 = A2 = A3 = R`, the weighted combination vanishes;
this is the algebraic form of the `s = 1` pole-residue cancellation. -/
lemma heptagonalCombination_diagonal_zero (R : ℝ) :
    heptagonalCombination R R R R = 0 := by
  unfold heptagonalCombination
  linear_combination R * heptagonal_cancellation_1

/-! ## Finite `C_7` character algebra -/

/-- The seven character values `(1, w, w^2, w^3, w^4, w^5, w^6)` on `C_7 ≅ Fin 7`. -/
noncomputable def chi7 (w : ℂ) : Fin 7 → ℂ :=
  ![1, w, w ^ 2, w ^ 3, w ^ 4, w ^ 5, w ^ 6]

@[simp] lemma chi7_zero (w : ℂ) : chi7 w 0 = 1 := rfl
@[simp] lemma chi7_one (w : ℂ) : chi7 w 1 = w := rfl
@[simp] lemma chi7_two (w : ℂ) : chi7 w 2 = w ^ 2 := rfl
@[simp] lemma chi7_three (w : ℂ) : chi7 w 3 = w ^ 3 := rfl
@[simp] lemma chi7_four (w : ℂ) : chi7 w 4 = w ^ 4 := rfl
@[simp] lemma chi7_five (w : ℂ) : chi7 w 5 = w ^ 5 := rfl
@[simp] lemma chi7_six (w : ℂ) : chi7 w 6 = w ^ 6 := rfl

/-- If `w^6 + w^5 + w^4 + w^3 + w^2 + w + 1 = 0`, then `w` is a seventh root
of unity: `w^7 = 1`. -/
lemma seventh_root_pow_seven {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) : w ^ 7 = 1 := by
  have hfac : (w - 1) * (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 7 - 1 := by
    ring
  rw [hw, mul_zero] at hfac
  exact sub_eq_zero.mp hfac.symm

lemma seventh_root_ne_one {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) : w ≠ 1 := by
  intro h
  rw [h] at hw
  norm_num at hw

/-- Sum of the seven character values vanishes. -/
lemma chi7_sum_zero {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 7, chi7 w k) = 0 := by
  simp [chi7, Fin.sum_univ_seven]
  linear_combination hw

/-- Sum of squares of the seven character values also vanishes. -/
lemma chi7_sq_sum_zero {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 7, chi7 w k * chi7 w k) = 0 := by
  have hw7 : w ^ 7 = 1 := seventh_root_pow_seven hw
  have hne : w ≠ 1 := seventh_root_ne_one hw
  have hw2_ne_one : w ^ 2 ≠ 1 := by
    intro h2
    apply hne
    have h7 : w ^ 7 = w := by
      calc
        w ^ 7 = (w ^ 2) ^ 3 * w := by ring
        _ = 1 ^ 3 * w := by rw [h2]
        _ = w := by ring
    rw [hw7] at h7
    exact h7.symm
  have hsum : (∑ k ∈ Finset.range 7, (w ^ 2) ^ k) = 0 := by
    rw [geom_sum_eq hw2_ne_one 7]
    have h2 : (w ^ 2) ^ 7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]
    rw [h2, sub_self, zero_div]
  have hfin : (∑ k : Fin 7, chi7 w k * chi7 w k) =
      ∑ k ∈ Finset.range 7, (w ^ 2) ^ k := by
    simp [chi7, Fin.sum_univ_seven, Finset.sum_range_succ]
    ring
  rw [hfin, hsum]

/-- Every character value has seventh power `1`. -/
lemma chi7_pow_seven {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (k : Fin 7) :
    chi7 w k ^ 7 = 1 := by
  have hw7 : w ^ 7 = 1 := seventh_root_pow_seven hw
  fin_cases k
  · simp [chi7]
  · simpa [chi7] using hw7
  · change (w ^ 2) ^ 7 = 1
    rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]
  · change (w ^ 3) ^ 7 = 1
    rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]
  · change (w ^ 4) ^ 7 = 1
    rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]
  · change (w ^ 5) ^ 7 = 1
    rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]
  · change (w ^ 6) ^ 7 = 1
    rw [← pow_mul, mul_comm, pow_mul, hw7, one_pow]

/-- Symmetric `C_7` character combination with class sums
`(z0, z1, z2, z3, z3, z2, z1)`. -/
noncomputable def symmetricCharacterCombination (w z0 z1 z2 z3 : ℂ) : ℂ :=
  z0 + w * z1 + w ^ 2 * z2 + w ^ 3 * z3 + w ^ 4 * z3 + w ^ 5 * z2 + w ^ 6 * z1

/-- Rewriting the symmetric character combination using the pair sums. -/
lemma symmetricCharacterCombination_eq_pair_sums (w z0 z1 z2 z3 : ℂ) :
    symmetricCharacterCombination w z0 z1 z2 z3 =
      z0 + (w + w ^ 6) * z1 + (w ^ 2 + w ^ 5) * z2 + (w ^ 3 + w ^ 4) * z3 := by
  unfold symmetricCharacterCombination
  ring

/-- The three symmetric pair sums add to `-1`. -/
lemma pair_sums_add {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (w + w ^ 6) + (w ^ 2 + w ^ 5) + (w ^ 3 + w ^ 4) = -1 := by
  linear_combination hw

/-- The sum of the four symmetric `C_7` coefficients (trivial `1/4` plus the
three pair sums divided by `4`) vanishes. -/
lemma chi7_coefficients_sum_zero {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (1 / 4 : ℂ) + (w + w ^ 6) / 4 + (w ^ 2 + w ^ 5) / 4 + (w ^ 3 + w ^ 4) / 4 = 0 := by
  have h := pair_sums_add hw
  linear_combination h / 4

/-- The complex symmetric character combination cancels on the diagonal
`z0 = z1 = z2 = z3 = R`. -/
lemma symmetricCharacterCombination_diagonal_zero {w : ℂ}
    (hw : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (R : ℂ) :
    symmetricCharacterCombination w R R R R = 0 := by
  rw [symmetricCharacterCombination_eq_pair_sums]
  have h := chi7_coefficients_sum_zero hw
  linear_combination 4 * R * h

end BerggrenZeta.DihedralForestD71
