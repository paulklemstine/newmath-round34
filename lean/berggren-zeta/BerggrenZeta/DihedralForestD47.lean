import Mathlib

/-!
# `D = -47` dihedral class-group coefficient / character model

For `K = Q(sqrt(-47))` the class group is cyclic of order five and the
reduced primitive positive-definite forms of discriminant `-47` are

* `Q1(x,y) = x^2 + x y + 12 y^2`,
* `Q2⁺(x,y) = 2 x^2 + x y + 6 y^2`,
* `Q2⁻(x,y) = 2 x^2 - x y + 6 y^2`,
* `Q3⁺(x,y) = 3 x^2 + x y + 4 y^2`,
* `Q3⁻(x,y) = 3 x^2 - x y + 4 y^2`.

This module formalizes the unconditional finite/algebraic part of the
Round-27/28 `D = -47` class-character decomposition:

1. Norm-preserving reflection bijections `Q2⁺(x,y) = Q2⁻(x,-y)` and
   `Q3⁺(x,y) = Q3⁻(x,-y)`, and the resulting equalities of representation
   counts (`repCount`, `primRepCount`) and formal coefficient sequences
   (`formalZ`).
2. The exact real golden-ratio pole-residue cancellation
   `1 + (phi - 1) - phi = 0`, the Galois conjugate `psi = 1 - phi`, and the
   real combination weights
   `((phi - 1)/2, -phi/2)` whose coefficient sum is zero (with the
   conjugate combination obtained by swapping the two weights).
3. Finite `C_5` character algebra: for `w` satisfying
   `w^4 + w^3 + w^2 + w + 1 = 0`, the character values
   `(1, w, w^2, w^3, w^4)` have zero sum, `w^5 = 1`, the symmetric pair sums
   `w + w^4` and `w^2 + w^3` satisfy `t^2 + t - 1 = 0`, and the full
   symmetric character combination reduces to the real coefficient weights.

Not formalized here (honest analytic gap): convergence of the infinite
Epstein series `Z_{Qj}(s) = sum_{(x,y) != 0} Q_j(x,y)^(-s)`, the common
residue `2*pi/sqrt(47)`, the identification of the two conjugate
combinations with the weight-one newforms of level `47` over `Q(sqrt 5)`
(LMFDB orbit `47.1.b.a`), the primitive factor `1/zeta(2s)`, and any
entireness or modularity statement.  Those require analytic number theory /
modular forms beyond this finite algebraic module.
-/

namespace BerggrenZeta.DihedralForestD47

open scoped BigOperators

/-! ## The five reduced forms and reflection symmetries -/

/-- Reduced primitive form `[1,1,12]` of discriminant `-47`. -/
def Q1 (x y : ℤ) : ℤ := x ^ 2 + x * y + 12 * y ^ 2

/-- Reduced primitive form `[2,1,6]` of discriminant `-47`. -/
def Q2p (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 6 * y ^ 2

/-- Reduced primitive form `[2,-1,6]` of discriminant `-47`. -/
def Q2m (x y : ℤ) : ℤ := 2 * x ^ 2 - x * y + 6 * y ^ 2

/-- Reduced primitive form `[3,1,4]` of discriminant `-47`. -/
def Q3p (x y : ℤ) : ℤ := 3 * x ^ 2 + x * y + 4 * y ^ 2

/-- Reduced primitive form `[3,-1,4]` of discriminant `-47`. -/
def Q3m (x y : ℤ) : ℤ := 3 * x ^ 2 - x * y + 4 * y ^ 2

/-! ### Discriminants -/

/-- Discriminant `b^2 - 4ac` of a binary form `a x^2 + b x y + c y^2`. -/
def disc (a b c : ℤ) : ℤ := b ^ 2 - 4 * a * c

lemma disc_Q1 : disc 1 1 12 = -47 := by norm_num [disc]
lemma disc_Q2p : disc 2 1 6 = -47 := by norm_num [disc]
lemma disc_Q2m : disc 2 (-1) 6 = -47 := by norm_num [disc]
lemma disc_Q3p : disc 3 1 4 = -47 := by norm_num [disc]
lemma disc_Q3m : disc 3 (-1) 4 = -47 := by norm_num [disc]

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

/-! ## Golden-ratio weights and Galois conjugation -/

/-- The first `D = -47` weight `(phi - 1)/2 = cos(2*pi/5)`.
This is the coefficient of `A1 = Z_{Q2+}` in the real combination `L1`. -/
noncomputable def weight1 (x : ℝ) : ℝ := (x - 1) / 2

/-- The second `D = -47` weight `-phi/2 = cos(4*pi/5)`.
This is the coefficient of `A2 = Z_{Q3+}` in `L1`. -/
noncomputable def weight2 (x : ℝ) : ℝ := -x / 2

/-- Exact algebraic pole-residue cancellation at the golden ratio:
`1 + (phi - 1) - phi = 0`. -/
lemma phi_pole_residue_cancellation :
    (1 : ℝ) + (Real.goldenRatio - 1) - Real.goldenRatio = 0 := by
  ring

/-- The same cancellation at the Galois conjugate `psi = 1 - phi`. -/
lemma psi_pole_residue_cancellation :
    (1 : ℝ) + (Real.goldenConj - 1) - Real.goldenConj = 0 := by
  ring

/-- Galois conjugation sends `phi` to `psi = 1 - phi`. -/
lemma goldenConj_eq_one_sub_goldenRatio :
    Real.goldenConj = 1 - Real.goldenRatio := by
  linarith [Real.goldenRatio_add_goldenConj]

/-- The two roots of `X^2 - X - 1`: `phi^2 = phi + 1`. -/
lemma goldenRatio_quadratic : Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
  have h := Real.goldenRatio_sq
  linarith

/-- The conjugate also satisfies `psi^2 - psi - 1 = 0`. -/
lemma goldenConj_quadratic : Real.goldenConj ^ 2 - Real.goldenConj - 1 = 0 := by
  have h := Real.goldenConj_sq
  linarith

/-- The coefficient sum in the `L1` combination `A0/2 + c1 A1 + c2 A2`
vanishes: `1/2 + (phi - 1)/2 - phi/2 = 0`. -/
lemma weight_sum_zero_at_phi :
    (1 / 2 : ℝ) + weight1 Real.goldenRatio + weight2 Real.goldenRatio = 0 := by
  unfold weight1 weight2
  ring

/-- The same coefficient sum at the conjugate `psi`. -/
lemma weight_sum_zero_at_psi :
    (1 / 2 : ℝ) + weight1 Real.goldenConj + weight2 Real.goldenConj = 0 := by
  unfold weight1 weight2
  ring

/-- Galois conjugation swaps the two weights: `weight1(1 - x) = weight2(x)`. -/
lemma weight1_one_sub (x : ℝ) : weight1 (1 - x) = weight2 x := by
  unfold weight1 weight2
  ring

/-- Galois conjugation swaps the two weights: `weight2(1 - x) = weight1(x)`. -/
lemma weight2_one_sub (x : ℝ) : weight2 (1 - x) = weight1 x := by
  unfold weight1 weight2
  ring

/-- Explicit conjugate weights: `weight1 psi = weight2 phi`. -/
lemma weight1_goldenConj_eq_weight2_goldenRatio :
    weight1 Real.goldenConj = weight2 Real.goldenRatio := by
  rw [goldenConj_eq_one_sub_goldenRatio]
  exact weight1_one_sub Real.goldenRatio

/-- Explicit conjugate weights: `weight2 psi = weight1 phi`. -/
lemma weight2_goldenConj_eq_weight1_goldenRatio :
    weight2 Real.goldenConj = weight1 Real.goldenRatio := by
  rw [goldenConj_eq_one_sub_goldenRatio]
  exact weight2_one_sub Real.goldenRatio

/-- The real `L1` combination of the three norm-distinct class series. -/
noncomputable def L1Combination (A0 A1 A2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * A0 + weight1 Real.goldenRatio * A1 +
    weight2 Real.goldenRatio * A2

/-- The Galois-conjugate real `L2` combination. -/
noncomputable def L2Combination (A0 A1 A2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * A0 + weight2 Real.goldenRatio * A1 +
    weight1 Real.goldenRatio * A2

/-- On the diagonal `A0 = A1 = A2 = R`, the `L1` combination vanishes; this is
the algebraic form of pole-residue cancellation at `s = 1`. -/
lemma L1Combination_diagonal_zero (R : ℝ) : L1Combination R R R = 0 := by
  unfold L1Combination weight1 weight2
  ring

lemma L2Combination_diagonal_zero (R : ℝ) : L2Combination R R R = 0 := by
  unfold L2Combination weight1 weight2
  ring

/-- The trace combination `L1 + L2` has weights `1/2, -1/2, -1/2`. -/
lemma L1Combination_add_L2Combination (A0 A1 A2 : ℝ) :
    L1Combination A0 A1 A2 + L2Combination A0 A1 A2 =
      A0 - (1 / 2 : ℝ) * A1 - (1 / 2 : ℝ) * A2 := by
  unfold L1Combination L2Combination weight1 weight2
  ring

/-! ## Finite `C_5` character algebra -/

/-- The five character values `(1, w, w^2, w^3, w^4)` on `C_5 ≅ Fin 5`. -/
noncomputable def chi5 (w : ℂ) : Fin 5 → ℂ := ![1, w, w ^ 2, w ^ 3, w ^ 4]

@[simp] lemma chi5_zero (w : ℂ) : chi5 w 0 = 1 := rfl
@[simp] lemma chi5_one (w : ℂ) : chi5 w 1 = w := rfl
@[simp] lemma chi5_two (w : ℂ) : chi5 w 2 = w ^ 2 := rfl
@[simp] lemma chi5_three (w : ℂ) : chi5 w 3 = w ^ 3 := rfl
@[simp] lemma chi5_four (w : ℂ) : chi5 w 4 = w ^ 4 := rfl

/-- If `w^4 + w^3 + w^2 + w + 1 = 0`, then `w` is a primitive fifth root:
`w^5 = 1` and `w ≠ 1`. -/
lemma fifth_root_pow_five {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) : w ^ 5 = 1 := by
  have hfac : (w - 1) * (w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 5 - 1 := by
    ring
  rw [hw, mul_zero] at hfac
  exact sub_eq_zero.mp hfac.symm

lemma fifth_root_ne_one {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) : w ≠ 1 := by
  intro h
  rw [h] at hw
  norm_num at hw

/-- Sum of the five character values vanishes. -/
lemma chi5_sum_zero {w : ℂ} (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 5, chi5 w k) = 0 := by
  simp [chi5, Fin.sum_univ_five]
  linear_combination hw

/-- Sum of squares of the five character values also vanishes. -/
lemma chi5_sq_sum_zero {w : ℂ} (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 5, chi5 w k * chi5 w k) = 0 := by
  have hw5 : w ^ 5 = 1 := fifth_root_pow_five hw
  have hw6 : w ^ 6 = w := by
    calc
      w ^ 6 = w ^ 5 * w := by ring
      _ = w := by rw [hw5]; ring
  have hw7 : w ^ 7 = w ^ 2 := by
    calc
      w ^ 7 = w ^ 5 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hw5]; ring
  have hw8 : w ^ 8 = w ^ 3 := by
    calc
      w ^ 8 = w ^ 5 * w ^ 3 := by ring
      _ = w ^ 3 := by rw [hw5]; ring
  simp only [chi5_zero, chi5_one, chi5_two, chi5_three, chi5_four,
    Fin.sum_univ_five]
  calc
    1 * 1 + w * w + w ^ 2 * w ^ 2 + w ^ 3 * w ^ 3 + w ^ 4 * w ^ 4
        = 1 + w ^ 2 + w ^ 4 + w ^ 6 + w ^ 8 := by ring
    _ = 1 + w ^ 2 + w ^ 4 + w + w ^ 3 := by rw [hw6, hw8]
    _ = 0 := by
      linear_combination hw

/-- Character value `chi5 w k` to the fifth power is `1`. -/
lemma chi5_pow_five {w : ℂ} (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0)
    (k : Fin 5) : chi5 w k ^ 5 = 1 := by
  have hw5 : w ^ 5 = 1 := fifth_root_pow_five hw
  fin_cases k
  · simp [chi5]
  · simpa [chi5] using hw5
  · change (w ^ 2) ^ 5 = 1
    calc
      (w ^ 2) ^ 5 = (w ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hw5]; ring
  · change (w ^ 3) ^ 5 = 1
    calc
      (w ^ 3) ^ 5 = (w ^ 5) ^ 3 := by ring
      _ = 1 := by rw [hw5]; ring
  · change (w ^ 4) ^ 5 = 1
    calc
      (w ^ 4) ^ 5 = (w ^ 5) ^ 4 := by ring
      _ = 1 := by rw [hw5]; ring

/-- The symmetric pair sum `w + w^4` satisfies `t^2 + t - 1 = 0`. -/
lemma pair_sum_quadratic {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (w + w ^ 4) ^ 2 + (w + w ^ 4) - 1 = 0 := by
  have hw5 : w ^ 5 = 1 := fifth_root_pow_five hw
  have hw8 : w ^ 8 = w ^ 3 := by
    calc
      w ^ 8 = w ^ 5 * w ^ 3 := by ring
      _ = w ^ 3 := by rw [hw5]; ring
  calc
    (w + w ^ 4) ^ 2 + (w + w ^ 4) - 1
        = (w ^ 2 + 2 * w ^ 5 + w ^ 8) + (w + w ^ 4) - 1 := by ring
    _ = (w ^ 2 + 2 * 1 + w ^ 3) + (w + w ^ 4) - 1 := by rw [hw5, hw8]
    _ = w ^ 4 + w ^ 3 + w ^ 2 + w + 1 := by ring
    _ = 0 := hw

/-- The other symmetric pair sum `w^2 + w^3` satisfies the same quadratic
`t^2 + t - 1 = 0`. -/
lemma pair_sum2_quadratic {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (w ^ 2 + w ^ 3) ^ 2 + (w ^ 2 + w ^ 3) - 1 = 0 := by
  have hw5 : w ^ 5 = 1 := fifth_root_pow_five hw
  have hw6 : w ^ 6 = w := by
    calc
      w ^ 6 = w ^ 5 * w := by ring
      _ = w := by rw [hw5]; ring
  have hw7 : w ^ 7 = w ^ 2 := by
    calc
      w ^ 7 = w ^ 5 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hw5]; ring
  calc
    (w ^ 2 + w ^ 3) ^ 2 + (w ^ 2 + w ^ 3) - 1
        = w ^ 4 + 2 * w ^ 5 + w ^ 6 + (w ^ 2 + w ^ 3) - 1 := by ring
    _ = w ^ 4 + 2 * 1 + w + (w ^ 2 + w ^ 3) - 1 := by rw [hw5, hw6]
    _ = w ^ 4 + w ^ 3 + w ^ 2 + w + 1 := by ring
    _ = 0 := hw

/-- The two pair sums add to `-1`. -/
lemma pair_sums_add {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (w + w ^ 4) + (w ^ 2 + w ^ 3) = -1 := by
  linear_combination hw

/-- Symmetric `C_5` character combination with class sums
`(z0, z1, z2, z2, z1)`: `z0 + w z1 + w^2 z2 + w^3 z2 + w^4 z1`. -/
noncomputable def symmetricCharacterCombination (w z0 z1 z2 : ℂ) : ℂ :=
  z0 + w * z1 + w ^ 2 * z2 + w ^ 3 * z2 + w ^ 4 * z1

/-- Rewriting the symmetric character combination using the pair sums. -/
lemma symmetricCharacterCombination_eq_pair_sums (w z0 z1 z2 : ℂ) :
    symmetricCharacterCombination w z0 z1 z2 =
      z0 + (w + w ^ 4) * z1 + (w ^ 2 + w ^ 3) * z2 := by
  unfold symmetricCharacterCombination
  ring

/-- With class sums `A0/2, A1/2, A2/2` the symmetric `C_5` combination is
`A0/2 + ((w+w^4)/2) A1 + ((w^2+w^3)/2) A2`. -/
lemma symmetricCharacterCombination_half_classes (w A0 A1 A2 : ℂ) :
    symmetricCharacterCombination w (A0 / 2) (A1 / 2) (A2 / 2) =
      (1 / 2 : ℂ) * A0 + ((w + w ^ 4) / 2) * A1 +
        ((w ^ 2 + w ^ 3) / 2) * A2 := by
  unfold symmetricCharacterCombination
  ring

/-- The sum of the two `C_5` symmetric coefficients is `-1/2`;
together with the trivial coefficient `1/2` this cancels the pole. -/
lemma symmetric_coefficients_sum_zero {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) :
    (1 / 2 : ℂ) + (w + w ^ 4) / 2 + (w ^ 2 + w ^ 3) / 2 = 0 := by
  have h := pair_sums_add hw
  linear_combination h / 2

/-- The complex symmetric character combination cancels on the diagonal
`A0 = A1 = A2 = R`. -/
lemma symmetricCharacterCombination_diagonal_zero {w : ℂ}
    (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (R : ℂ) :
    symmetricCharacterCombination w (R / 2) (R / 2) (R / 2) = 0 := by
  rw [symmetricCharacterCombination_half_classes]
  have h := symmetric_coefficients_sum_zero hw
  linear_combination R * h

end BerggrenZeta.DihedralForestD47
