import Mathlib

/-!
# `D = -23` finite coefficient / cubic class-character model

For `K = Q(sqrt(-23))` the class group is cyclic of order three and the
reduced primitive positive-definite forms of discriminant `-23` are

* `Q1(x,y) = x^2 + x y + 6 y^2`,
* `Q2(x,y) = 2 x^2 + x y + 3 y^2`,
* `Q3(x,y) = 2 x^2 - x y + 3 y^2`.

This file formalizes the unconditional finite/algebraic part of the Round-26
`D = -23` identity, at the level of representation-count coefficients (formal
Dirichlet coefficient sequences):

1. `Q2(x,y) = Q3(x,-y)` and, for every `n`, the representation counts
   `repCount Q2 n = repCount Q3 n` (and the same for primitive counts).
2. The signed coefficient combination
   `r_1(n) - (r_2(n) + r_3(n))/2 = r_1(n) - r_2(n)`
   equals twice the coefficient `Lcoeff n = (r_1(n)-r_2(n))/2`.
3. Cubic class-character orthogonality over `Fin 3` and the identity that the
   full character combination `r_1 + w r_2 + w^2 r_3` (with `w^2+w+1=0`)
   equals `2 * Lcoeff`, hence equals the signed combination.

Not formalized here (honest analytic gap): convergence of the infinite
Epstein series, the residue `2*pi/sqrt(23)` of each individual class series,
the identification of the resulting entire Dirichlet series with the
`S_3` Artin `L`-function of `eta(tau)eta(23 tau)` (equivalently the Hecke
`L`-function of the order-three class character), and the primitive factor
`1/zeta(2s)`.  Those require Mathlib analytic number theory / modular forms
beyond this finite algebraic module.
-/

namespace BerggrenZeta.CubicForestD23

open scoped BigOperators

/-! ## The three reduced forms and the reflection symmetry -/

/-- Reduced primitive form `[1,1,6]` of discriminant `-23`. -/
def Q1 (x y : ℤ) : ℤ := x ^ 2 + x * y + 6 * y ^ 2

/-- Reduced primitive form `[2,1,3]` of discriminant `-23`. -/
def Q2 (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 3 * y ^ 2

/-- Reduced primitive form `[2,-1,3]` of discriminant `-23`. -/
def Q3 (x y : ℤ) : ℤ := 2 * x ^ 2 - x * y + 3 * y ^ 2

/-- Reflection symmetry of the two non-principal reduced forms. -/
lemma Q2_eq_Q3_neg_y (x y : ℤ) : Q2 x y = Q3 x (-y) := by
  unfold Q2 Q3
  ring

lemma Q2_neg_y_eq_Q3 (x y : ℤ) : Q2 x (-y) = Q3 x y := by
  unfold Q2 Q3
  ring

lemma Q3_eq_Q2_neg_y (x y : ℤ) : Q3 x y = Q2 x (-y) := by
  unfold Q2 Q3
  ring

/-! ## Representation-count coefficients -/

/-- Coefficient sequence of the Epstein series: number of integer pairs
representing `n` by the binary quadratic form `Q`.  For `n > 0` this is the
finite representation number; `Nat.card` is used uniformly on all `n`. -/
noncomputable def repCount (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // Q p.1 p.2 = (n : ℤ)}

/-- Primitive representation number coefficient. -/
noncomputable def primRepCount (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // Q p.1 p.2 = (n : ℤ) ∧
    Nat.Coprime p.1.natAbs p.2.natAbs}

/-- Bijection of representation subtypes induced by `(x,y) ↦ (x,-y)`. -/
noncomputable def repEquivQ3 (n : ℕ) :
    {p : ℤ × ℤ // Q2 p.1 p.2 = (n : ℤ)} ≃
      {p : ℤ × ℤ // Q3 p.1 p.2 = (n : ℤ)} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    rw [← Q2_eq_Q3_neg_y]
    exact p.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    rw [Q2_neg_y_eq_Q3]
    exact p.2⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp
  right_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, h⟩
    simp

/-- `Z_Q2 = Z_Q3` at the coefficient level. -/
lemma repCount_Q2_eq_Q3 (n : ℕ) : repCount Q2 n = repCount Q3 n :=
  Nat.card_congr (repEquivQ3 n)

/-- Primitive version of the bijection, preserving coprimality. -/
noncomputable def primRepEquivQ3 (n : ℕ) :
    {p : ℤ × ℤ // Q2 p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} ≃
    {p : ℤ × ℤ // Q3 p.1 p.2 = (n : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs} where
  toFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [← Q2_eq_Q3_neg_y]
      exact p.2.1
    · simpa [Int.natAbs_neg] using p.2.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    refine ⟨?_, ?_⟩
    · rw [Q2_neg_y_eq_Q3]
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

lemma primRepCount_Q2_eq_Q3 (n : ℕ) :
    primRepCount Q2 n = primRepCount Q3 n :=
  Nat.card_congr (primRepEquivQ3 n)

/-! ## Coefficient-level signed and class-character identities -/

/-- Formal coefficient sequence `r_Q(n)` over `ℚ`. -/
noncomputable def formalZ (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℚ :=
  (repCount Q n : ℚ)

lemma formalZ_Q2_eq_Q3 : formalZ Q2 = formalZ Q3 := by
  funext n
  unfold formalZ
  rw [repCount_Q2_eq_Q3]

/-- Signed coefficient `r_1(n) - 1/2 (r_2(n) + r_3(n))`. -/
noncomputable def signedCoeff (n : ℕ) : ℚ :=
  formalZ Q1 n - (1 / 2 : ℚ) * (formalZ Q2 n + formalZ Q3 n)

/-- The `L`-coefficient `a(n) = (r_1(n) - r_2(n))/2` (all representations). -/
noncomputable def lCoeff (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (formalZ Q1 n - formalZ Q2 n)

/-- Because `r_2 = r_3`, the signed combination reduces to `r_1 - r_2`. -/
lemma signedCoeff_eq_sub (n : ℕ) :
    signedCoeff n = formalZ Q1 n - formalZ Q2 n := by
  unfold signedCoeff
  rw [formalZ_Q2_eq_Q3]
  ring

/-- Coefficient form of `Z_Q1 - 1/2(Z_Q2+Z_Q3) = 2 L`: the signed
coefficient is twice the `L`-coefficient at every `n`. -/
lemma signedCoeff_eq_two_lCoeff (n : ℕ) :
    signedCoeff n = 2 * lCoeff n := by
  rw [signedCoeff_eq_sub, lCoeff]
  ring

lemma formal_signed_eq_two_L :
    signedCoeff = fun n => 2 * lCoeff n := by
  funext n
  exact signedCoeff_eq_two_lCoeff n

/-- The same coefficient identity for primitive representation counts. -/
noncomputable def primFormalZ (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℚ :=
  (primRepCount Q n : ℚ)

noncomputable def primSignedCoeff (n : ℕ) : ℚ :=
  primFormalZ Q1 n - (1 / 2 : ℚ) * (primFormalZ Q2 n + primFormalZ Q3 n)

noncomputable def primLCoeff (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (primFormalZ Q1 n - primFormalZ Q2 n)

lemma primFormalZ_Q2_eq_Q3 : primFormalZ Q2 = primFormalZ Q3 := by
  funext n
  unfold primFormalZ
  rw [primRepCount_Q2_eq_Q3]

lemma primSignedCoeff_eq_two_primLCoeff (n : ℕ) :
    primSignedCoeff n = 2 * primLCoeff n := by
  unfold primSignedCoeff primLCoeff
  rw [primFormalZ_Q2_eq_Q3]
  ring

/-! ## Cubic class-group characters and finite orthogonality -/

/-- The three character values `(1, w, w^2)` on `C_3 ≅ Fin 3`. -/
noncomputable def chi3 (w : ℂ) : Fin 3 → ℂ := ![1, w, w ^ 2]

@[simp] lemma chi3_zero (w : ℂ) : chi3 w 0 = 1 := rfl
@[simp] lemma chi3_one (w : ℂ) : chi3 w 1 = w := rfl
@[simp] lemma chi3_two (w : ℂ) : chi3 w 2 = w ^ 2 := rfl

/-- Sum of the three values of a primitive cubic character vanishes. -/
lemma chi3_sum_zero {w : ℂ} (hw : w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 3, chi3 w k) = 0 := by
  simp [chi3, Fin.sum_univ_three]
  linear_combination hw

/-- Orthogonality of the cubic character with itself (equivalently with its
conjugate): `sum_k chi(k)^2 = 0`. -/
lemma chi3_sq_sum_zero {w : ℂ} (hw : w ^ 2 + w + 1 = 0) :
    (∑ k : Fin 3, chi3 w k * chi3 w k) = 0 := by
  have hw3 : w ^ 3 = 1 := by
    have h : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
    rw [hw] at h
    rw [mul_zero] at h
    simpa using sub_eq_zero.mp h
  have hw4 : w ^ 4 = w := by
    calc
      w ^ 4 = w ^ 3 * w := by ring
      _ = w := by rw [hw3]; ring
  simp only [chi3_zero, chi3_one, chi3_two, Fin.sum_univ_three]
  ring_nf
  rw [hw4]
  linear_combination hw

/-- `chi(k)^3 = 1` for the primitive cubic character values. -/
lemma chi3_cube {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (k : Fin 3) :
    chi3 w k ^ 3 = 1 := by
  have hw3 : w ^ 3 = 1 := by
    have h : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
    rw [hw] at h
    rw [mul_zero] at h
    simpa using sub_eq_zero.mp h
  fin_cases k
  · simp [chi3]
  · simpa [chi3] using hw3
  · change (w ^ 2) ^ 3 = 1
    calc
      (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hw3]; ring

/-- Character combination `S0 + w S1 + w^2 S2` of the three class sums. -/
noncomputable def characterCombination (w S0 S1 S2 : ℂ) : ℂ :=
  S0 + w * S1 + w ^ 2 * S2

/-- The full character combination is the signed combination when the two
non-principal class sums agree (complex conjugation symmetry). -/
lemma characterCombination_eq_signed {w S0 S1 S2 : ℂ}
    (hsym : S1 = S2) (hw : w ^ 2 + w + 1 = 0) :
    characterCombination w S0 S1 S2 =
      S0 - (1 / 2 : ℂ) * (S1 + S2) := by
  have hsum : w + w ^ 2 = -1 := by linear_combination hw
  rw [← hsym]
  unfold characterCombination
  calc
    S0 + w * S1 + w ^ 2 * S1 = S0 + (w + w ^ 2) * S1 := by ring
    _ = S0 + (-1) * S1 := by rw [hsum]
    _ = S0 - (1 / 2 : ℂ) * (S1 + S1) := by ring

/-- Coefficient-level cubic class-character combination:
`(1/2)(r_1 + w r_2 + w^2 r_3)`. -/
noncomputable def classCharacterCoeff (w : ℂ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) *
    ((formalZ Q1 n : ℂ) + w * (formalZ Q2 n : ℂ) + w ^ 2 * (formalZ Q3 n : ℂ))

/-- The cubic class-character coefficient equals the `L`-coefficient. -/
lemma classCharacterCoeff_eq_lCoeff {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    classCharacterCoeff w n = (lCoeff n : ℂ) := by
  have hsum : w + w ^ 2 = -1 := by linear_combination hw
  have h23 : (repCount Q3 n : ℂ) = (repCount Q2 n : ℂ) := by
    rw [repCount_Q2_eq_Q3]
  unfold classCharacterCoeff lCoeff formalZ
  push_cast
  rw [h23]
  have hcomb :
      (repCount Q1 n : ℂ) + w * (repCount Q2 n : ℂ) +
          w ^ 2 * (repCount Q2 n : ℂ)
        = (repCount Q1 n : ℂ) - (repCount Q2 n : ℂ) := by
    linear_combination (repCount Q2 n : ℂ) * hsum
  rw [hcomb]

/-- At every coefficient `n`, the signed combination equals twice the
cubic class-character coefficient; equivalently it equals the full character
sum `r_1 + w r_2 + w^2 r_3`. -/
lemma signedCoeff_eq_two_classCharacter {w : ℂ} (hw : w ^ 2 + w + 1 = 0)
    (n : ℕ) :
    (signedCoeff n : ℂ) = 2 * classCharacterCoeff w n := by
  rw [signedCoeff_eq_two_lCoeff n]
  push_cast
  rw [← classCharacterCoeff_eq_lCoeff hw n]

/-- Function-level (formal Dirichlet coefficient) form of the identity. -/
lemma formal_signed_eq_class_character {w : ℂ} (hw : w ^ 2 + w + 1 = 0) :
    (fun n => (signedCoeff n : ℂ)) =
      fun n => 2 * classCharacterCoeff w n := by
  funext n
  exact signedCoeff_eq_two_classCharacter hw n

/-- The same character identity for primitive coefficients. -/
noncomputable def primClassCharacterCoeff (w : ℂ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) *
    ((primFormalZ Q1 n : ℂ) + w * (primFormalZ Q2 n : ℂ) +
      w ^ 2 * (primFormalZ Q3 n : ℂ))

lemma primClassCharacterCoeff_eq_primLCoeff {w : ℂ}
    (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    primClassCharacterCoeff w n = (primLCoeff n : ℂ) := by
  have hsum : w + w ^ 2 = -1 := by linear_combination hw
  have h23 : (primRepCount Q3 n : ℂ) = (primRepCount Q2 n : ℂ) := by
    rw [primRepCount_Q2_eq_Q3]
  unfold primClassCharacterCoeff primLCoeff primFormalZ
  push_cast
  rw [h23]
  have hcomb :
      (primRepCount Q1 n : ℂ) + w * (primRepCount Q2 n : ℂ) +
          w ^ 2 * (primRepCount Q2 n : ℂ)
        = (primRepCount Q1 n : ℂ) - (primRepCount Q2 n : ℂ) := by
    linear_combination (primRepCount Q2 n : ℂ) * hsum
  rw [hcomb]

lemma primSigned_eq_two_primClassCharacter {w : ℂ}
    (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    (primSignedCoeff n : ℂ) = 2 * primClassCharacterCoeff w n := by
  rw [primSignedCoeff_eq_two_primLCoeff n]
  push_cast
  rw [← primClassCharacterCoeff_eq_primLCoeff hw n]

end BerggrenZeta.CubicForestD23
