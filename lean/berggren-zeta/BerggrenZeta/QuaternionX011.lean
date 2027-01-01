import Mathlib

/-!
# Quaternary norm forms `Q0`, `Q1` for the maximal order in `B_{11,∞}`

This module formalizes the finite, exact part of the Round-30 `H4B` computation
for the definite quaternion algebra `B = (-1,-11)` ramified at `{11, ∞}`.

Two explicit integral quaternary positive-definite quadratic forms are used:

```
Q0(x1,x2,x3,x4) = x1² + x2² + 3x3² + 3x4² + x1*x3 + x2*x4
Q1(x1,x2,x3,x4) = 2x1² + 4x2² + 3x3² + 2x4² + 4x1*x2
                    + 2x1*x3 + x1*x4 + 5x2*x3 + 3x2*x4 + 2x3*x4
```

`Q0` is the norm form of a maximal order `O` of `B`, and `Q1` is the norm form
of a nonprincipal right ideal of reduced norm `2`; the two forms represent the
two ideal classes for `h(O) = 2`.

## Formalized content

1. **Positive-definiteness via exact sum-of-squares completions.**
   * `four_mul_Q0` / `four_mul_Q0R`:
     `4 Q0 = (2x1+x3)² + (2x2+x4)² + 11 x3² + 11 x4²`.
   * `eight_mul_Q1` / `eight_mul_Q1R`:
     `8 Q1 = (4x1+4x2+2x3+x4)² + (4x2+3x3+2x4)² + 11 x3² + 11 x4²`.
   * Consequences: `Q0_nonneg`, `Q1_nonneg`, `Q0_eq_zero_iff`,
     `Q1_eq_zero_iff`, `Q0_pos`, `Q1_pos` (and real versions
     `Q0R_nonneg`, `Q1R_nonneg`, `Q0R_eq_zero_iff`, `Q1R_eq_zero_iff`,
     `Q0R_pos`, `Q1R_pos`).  Positive-definiteness is thus proved by explicit
     sums of squares, not by numerical sampling.
2. **Exact representation counts at `n = 1,2,3,4`** (`repCount` over the box
   `{-2,-1,0,1,2}^4`):
   * `repCount_Q0_1 : repCount Q0 1 = 4`,
     `repCount_Q0_2 : repCount Q0 2 = 4`,
     `repCount_Q0_3 : repCount Q0 3 = 8`,
     `repCount_Q0_4 : repCount Q0 4 = 20`;
   * `repCount_Q1_1 : repCount Q1 1 = 0`,
     `repCount_Q1_2 : repCount Q1 2 = 12`,
     `repCount_Q1_3 : repCount Q1 3 = 12`,
     `repCount_Q1_4 : repCount Q1 4 = 12`.
   The bounds `Q0_coord_bounds_of_le_four` and `Q1_coord_bounds_of_le_four`
   prove that every integer representation of `n ≤ 4` by either form lies in
   this box, so these are the full integer representation numbers.
3. **The normalized difference.**
   * `thetaDiff n = r_Q0(n) - r_Q1(n)`,
     `normalizedDiff n = (r_Q0(n) - r_Q1(n)) / 4`.
   * `thetaDiff_values`:
     `(thetaDiff 1, thetaDiff 2, thetaDiff 3, thetaDiff 4) = (4,-8,-4,8)`.
   * `normalizedDiff_values`:
     `(normalizedDiff 1, normalizedDiff 2, normalizedDiff 3, normalizedDiff 4)
       = (1,-2,-1,2)`,
     matching the first four coefficients of
     `f11(τ) = η(τ)² η(11τ)² = q - 2q² - q³ + 2q⁴ + ...`.
4. **Formal common-Eisenstein cancellation.**  For abstract coefficient
   functions `E` (the common Eisenstein part) and `f`
   (`common_eisenstein_cancellation`):
   `(E n + (8/5) f n) - (E n - (12/5) f n) = 4 f n`.
   The class-number-two residue version `shared_pole_residue_cancellation`
   records `1 * R + (-1) * R = 0`, i.e. the nontrivial `C_2` character kills
   a common residue `R` (`classResidue_zero`).

## Honest scope / analytic gap

Only the finite algebraic and finite-enumeration statements above are
formalized.  The analytic/modular statements from
`experiments/pythagorean_zeta_round30_s28_gkp.py` and
`round30/track4-s28-gkp.md` are **not** formalized here: neither the
modularity of the theta series, nor the exact Eisenstein decomposition
`Θ_Q0 = E_2^(11) + (8/5) f11`, `Θ_Q1 = E_2^(11) - (12/5) f11`, nor
`Θ_Q0 - Θ_Q1 = 4 f11` for all `n`, nor the identification of the residue of
the Eisenstein series with a pole residue at `s = 1`.  The common-term lemma is
purely algebraic; the analytic Eisenstein cancellation remains a classical
modular-form input.
-/

namespace BerggrenZeta.QuaternionX011

open scoped BigOperators

/-! ## The two integral quaternary forms -/

/-- The norm form of the maximal order `O = ⟨1, i, (1+j)/2, (i+k)/2⟩` of
`B_{11,∞}` in coordinates on the `ℤ`-basis. -/
def Q0 (x1 x2 x3 x4 : ℤ) : ℤ :=
  x1 ^ 2 + x2 ^ 2 + 3 * x3 ^ 2 + 3 * x4 ^ 2 + x1 * x3 + x2 * x4

/-- The norm form of a nonprincipal right ideal of reduced norm `2` in the
maximal order of `B_{11,∞}`. -/
def Q1 (x1 x2 x3 x4 : ℤ) : ℤ :=
  2 * x1 ^ 2 + 4 * x2 ^ 2 + 3 * x3 ^ 2 + 2 * x4 ^ 2 + 4 * x1 * x2 +
    2 * x1 * x3 + x1 * x4 + 5 * x2 * x3 + 3 * x2 * x4 + 2 * x3 * x4

/-- Real version of `Q0` on `ℝ^4`. -/
def Q0R (x1 x2 x3 x4 : ℝ) : ℝ :=
  x1 ^ 2 + x2 ^ 2 + 3 * x3 ^ 2 + 3 * x4 ^ 2 + x1 * x3 + x2 * x4

/-- Real version of `Q1` on `ℝ^4`. -/
def Q1R (x1 x2 x3 x4 : ℝ) : ℝ :=
  2 * x1 ^ 2 + 4 * x2 ^ 2 + 3 * x3 ^ 2 + 2 * x4 ^ 2 + 4 * x1 * x2 +
    2 * x1 * x3 + x1 * x4 + 5 * x2 * x3 + 3 * x2 * x4 + 2 * x3 * x4

/-! ## Sum-of-squares completions -/

/-- Exact integral sum-of-squares completion of `Q0`. -/
lemma four_mul_Q0 (x1 x2 x3 x4 : ℤ) :
    4 * Q0 x1 x2 x3 x4 =
      (2 * x1 + x3) ^ 2 + (2 * x2 + x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 := by
  unfold Q0
  ring

/-- Exact integral sum-of-squares completion of `Q1`. -/
lemma eight_mul_Q1 (x1 x2 x3 x4 : ℤ) :
    8 * Q1 x1 x2 x3 x4 =
      (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 +
        (4 * x2 + 3 * x3 + 2 * x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 := by
  unfold Q1
  ring

/-- Exact real sum-of-squares completion of `Q0`. -/
lemma four_mul_Q0R (x1 x2 x3 x4 : ℝ) :
    4 * Q0R x1 x2 x3 x4 =
      (2 * x1 + x3) ^ 2 + (2 * x2 + x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 := by
  unfold Q0R
  ring

/-- Exact real sum-of-squares completion of `Q1`. -/
lemma eight_mul_Q1R (x1 x2 x3 x4 : ℝ) :
    8 * Q1R x1 x2 x3 x4 =
      (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 +
        (4 * x2 + 3 * x3 + 2 * x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 := by
  unfold Q1R
  ring

/-! ## Positive-definiteness -/

lemma Q0_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q0 x1 x2 x3 x4 := by
  have h := four_mul_Q0 x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
    sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q1_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q1 x1 x2 x3 x4 := by
  have h := eight_mul_Q1 x1 x2 x3 x4
  nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
    sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
    sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q0R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q0R x1 x2 x3 x4 := by
  have h := four_mul_Q0R x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x3), sq_nonneg (2 * x2 + x4),
    sq_nonneg x3, sq_nonneg x4]

lemma Q1R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q1R x1 x2 x3 x4 := by
  have h := eight_mul_Q1R x1 x2 x3 x4
  nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4),
    sq_nonneg (4 * x2 + 3 * x3 + 2 * x4), sq_nonneg x3, sq_nonneg x4]

lemma Q0_eq_zero_iff (x1 x2 x3 x4 : ℤ) :
    Q0 x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := four_mul_Q0 x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have h13 : (2 * x1 + x3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have h24 : (2 * x2 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have h3 : (x3 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have h4 : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp h3
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp h4
    have h13' : 2 * x1 + x3 = 0 := sq_eq_zero_iff.mp h13
    have h24' : 2 * x2 + x4 = 0 := sq_eq_zero_iff.mp h24
    refine ⟨?_, ?_, hx3, hx4⟩
    · omega
    · omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q0]

lemma Q1_eq_zero_iff (x1 x2 x3 x4 : ℤ) :
    Q1 x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := eight_mul_Q1 x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hB1 : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hB2 : (4 * x2 + 3 * x3 + 2 * x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have h3 : (x3 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have h4 : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp h3
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp h4
    have hB1' : 4 * x1 + 4 * x2 + 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hB1
    have hB2' : 4 * x2 + 3 * x3 + 2 * x4 = 0 := sq_eq_zero_iff.mp hB2
    refine ⟨?_, ?_, hx3, hx4⟩
    · omega
    · omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q1]

lemma Q0R_eq_zero_iff (x1 x2 x3 x4 : ℝ) :
    Q0R x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := four_mul_Q0R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have h13 : (2 * x1 + x3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3), sq_nonneg (2 * x2 + x4),
        sq_nonneg x3, sq_nonneg x4]
    have h24 : (2 * x2 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3), sq_nonneg (2 * x2 + x4),
        sq_nonneg x3, sq_nonneg x4]
    have h3 : x3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3), sq_nonneg (2 * x2 + x4),
        sq_nonneg x3, sq_nonneg x4]
    have h4 : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x3), sq_nonneg (2 * x2 + x4),
        sq_nonneg x3, sq_nonneg x4]
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp h3
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp h4
    have h13' : 2 * x1 + x3 = 0 := sq_eq_zero_iff.mp h13
    have h24' : 2 * x2 + x4 = 0 := sq_eq_zero_iff.mp h24
    refine ⟨?_, ?_, hx3, hx4⟩
    · linarith
    · linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q0R]

lemma Q1R_eq_zero_iff (x1 x2 x3 x4 : ℝ) :
    Q1R x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := eight_mul_Q1R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hB1 : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4), sq_nonneg x3, sq_nonneg x4]
    have hB2 : (4 * x2 + 3 * x3 + 2 * x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4), sq_nonneg x3, sq_nonneg x4]
    have h3 : x3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4), sq_nonneg x3, sq_nonneg x4]
    have h4 : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4),
        sq_nonneg (4 * x2 + 3 * x3 + 2 * x4), sq_nonneg x3, sq_nonneg x4]
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp h3
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp h4
    have hB1' : 4 * x1 + 4 * x2 + 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hB1
    have hB2' : 4 * x2 + 3 * x3 + 2 * x4 = 0 := sq_eq_zero_iff.mp hB2
    refine ⟨?_, ?_, hx3, hx4⟩
    · linarith
    · linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q1R]

/-- `Q0` is strictly positive at every nonzero real vector. -/
theorem Q0R_pos (x1 x2 x3 x4 : ℝ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q0R x1 x2 x3 x4 := by
  have hnonneg := Q0R_nonneg x1 x2 x3 x4
  have hne0 : Q0R x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have hz := (Q0R_eq_zero_iff x1 x2 x3 x4).mp h0
    rcases hne with h | h | h | h
    · exact h hz.1
    · exact h hz.2.1
    · exact h hz.2.2.1
    · exact h hz.2.2.2
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-- `Q1` is strictly positive at every nonzero real vector. -/
theorem Q1R_pos (x1 x2 x3 x4 : ℝ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q1R x1 x2 x3 x4 := by
  have hnonneg := Q1R_nonneg x1 x2 x3 x4
  have hne0 : Q1R x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have hz := (Q1R_eq_zero_iff x1 x2 x3 x4).mp h0
    rcases hne with h | h | h | h
    · exact h hz.1
    · exact h hz.2.1
    · exact h hz.2.2.1
    · exact h hz.2.2.2
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-- `Q0` is strictly positive at every nonzero integer vector. -/
theorem Q0_pos_of_ne_zero (x1 x2 x3 x4 : ℤ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q0 x1 x2 x3 x4 := by
  have hnonneg := Q0_nonneg x1 x2 x3 x4
  have hne0 : Q0 x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have hz := (Q0_eq_zero_iff x1 x2 x3 x4).mp h0
    rcases hne with h | h | h | h
    · exact h hz.1
    · exact h hz.2.1
    · exact h hz.2.2.1
    · exact h hz.2.2.2
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-- `Q1` is strictly positive at every nonzero integer vector. -/
theorem Q1_pos_of_ne_zero (x1 x2 x3 x4 : ℤ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q1 x1 x2 x3 x4 := by
  have hnonneg := Q1_nonneg x1 x2 x3 x4
  have hne0 : Q1 x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have hz := (Q1_eq_zero_iff x1 x2 x3 x4).mp h0
    rcases hne with h | h | h | h
    · exact h hz.1
    · exact h hz.2.1
    · exact h hz.2.2.1
    · exact h hz.2.2.2
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-! ## Completeness of the box `{-2,-1,0,1,2}^4` for `n ≤ 4` -/

/-- Strong `x1` bound for `Q1`: `11 x1² ≤ 12 Q1` (Schur complement of the
`x1`-pivot is `11/12`).  Certified by the exact integer identity
`92 (12 Q1 - 11 x1²) = 69 A² + 3 B² + 44 C²`. -/
lemma eleven_mul_Q1_le (x1 x2 x3 x4 : ℤ) :
    11 * x1 ^ 2 ≤ 12 * Q1 x1 x2 x3 x4 := by
  have hid : 92 * (12 * Q1 x1 x2 x3 x4 - 11 * x1 ^ 2) =
      69 * (8 * x2 + 4 * x1 + 5 * x3 + 3 * x4) ^ 2 +
        3 * (23 * x3 + x4 - 4 * x1) ^ 2 +
        44 * (6 * x4 - x1) ^ 2 := by
    unfold Q1
    ring
  have hsq : 0 ≤ 92 * (12 * Q1 x1 x2 x3 x4 - 11 * x1 ^ 2) := by
    rw [hid]
    nlinarith [sq_nonneg (8 * x2 + 4 * x1 + 5 * x3 + 3 * x4 : ℤ),
      sq_nonneg (23 * x3 + x4 - 4 * x1 : ℤ),
      sq_nonneg (6 * x4 - x1 : ℤ)]
  nlinarith

/-- Every integer representation of `n ≤ 4` by `Q0` has coordinates in
`[-2, 2]`. -/
lemma Q0_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q0 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : (2 * x1 + x3) ^ 2 + (2 * x2 + x4) ^ 2 +
      11 * x3 ^ 2 + 11 * x4 ^ 2 = 4 * (n : ℤ) := by
    have h4 := four_mul_Q0 x1 x2 x3 x4
    rw [h] at h4
    exact h4.symm
  have hn4 : 4 * (n : ℤ) ≤ 16 := by omega
  have h13 : (2 * x1 + x3) ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x2 + x4 : ℤ), sq_nonneg (x3 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h24 : (2 * x2 + x4) ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (x3 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h3 : 11 * x3 ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h4 : 11 * x4 ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
      sq_nonneg (x3 : ℤ)]
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x3 ≤ -2 := by omega
      nlinarith [sq_nonneg (x3 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x3 := by omega
      nlinarith [sq_nonneg (x3 - 2 : ℤ)]
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x4 ≤ -2 := by omega
      nlinarith [sq_nonneg (x4 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x4 := by omega
      nlinarith [sq_nonneg (x4 - 2 : ℤ)]
  have h13abs : |2 * x1 + x3| ≤ (4 : ℤ) := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    simpa using h13
  have h24abs : |2 * x2 + x4| ≤ (4 : ℤ) := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    simpa using h24
  have h13lo := (abs_le.mp h13abs).1
  have h13hi := (abs_le.mp h13abs).2
  have h24lo := (abs_le.mp h24abs).1
  have h24hi := (abs_le.mp h24abs).2
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- Every integer representation of `n ≤ 4` by `Q1` has coordinates in
`[-2, 2]`. -/
lemma Q1_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q1 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 +
      (4 * x2 + 3 * x3 + 2 * x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 =
      8 * (n : ℤ) := by
    have h8 := eight_mul_Q1 x1 x2 x3 x4
    rw [h] at h8
    exact h8.symm
  have hn8 : 8 * (n : ℤ) ≤ 32 := by omega
  have hB1 : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
      sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have hB2 : (4 * x2 + 3 * x3 + 2 * x4) ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
      sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have h3 : 11 * x3 ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
      sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have h4 : 11 * x4 ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
      sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ), sq_nonneg (x3 : ℤ)]
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x3 ≤ -2 := by omega
      nlinarith [sq_nonneg (x3 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x3 := by omega
      nlinarith [sq_nonneg (x3 - 2 : ℤ)]
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x4 ≤ -2 := by omega
      nlinarith [sq_nonneg (x4 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x4 := by omega
      nlinarith [sq_nonneg (x4 - 2 : ℤ)]
  have hB1abs : |4 * x1 + 4 * x2 + 2 * x3 + x4| ≤ (6 : ℤ) := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have h36 : (32 : ℤ) ≤ (6 : ℤ) ^ 2 := by norm_num
    exact hB1.trans h36
  have hB2abs : |4 * x2 + 3 * x3 + 2 * x4| ≤ (6 : ℤ) := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have h36 : (32 : ℤ) ≤ (6 : ℤ) ^ 2 := by norm_num
    exact hB2.trans h36
  have hB1lo := (abs_le.mp hB1abs).1
  have hB1hi := (abs_le.mp hB1abs).2
  have hB2lo := (abs_le.mp hB2abs).1
  have hB2hi := (abs_le.mp hB2abs).2
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x2 ≤ -3 := by omega
      nlinarith
    · by_contra hx
      have hx' : 3 ≤ x2 := by omega
      nlinarith
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x1 ≤ -3 := by omega
      have h11 := eleven_mul_Q1_le x1 x2 x3 x4
      rw [h] at h11
      have hsq : 9 ≤ x1 ^ 2 := by nlinarith [sq_nonneg (x1 + 3 : ℤ)]
      nlinarith
    · by_contra hx
      have hx' : 3 ≤ x1 := by omega
      have h11 := eleven_mul_Q1_le x1 x2 x3 x4
      rw [h] at h11
      have hsq : 9 ≤ x1 ^ 2 := by nlinarith [sq_nonneg (x1 - 3 : ℤ)]
      nlinarith
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, by omega, by omega, by omega, by omega⟩

/-! ## Finite representation counts -/

/-- Coordinates of the finite box `{-2,-1,0,1,2}`. -/
def boxCoords : List ℤ := [-2, -1, 0, 1, 2]

/-- The 625 integer vectors in `{-2,-1,0,1,2}^4`. -/
def boxList : List (ℤ × ℤ × ℤ × ℤ) :=
  boxCoords.flatMap fun x1 =>
    boxCoords.flatMap fun x2 =>
      boxCoords.flatMap fun x3 =>
        boxCoords.map fun x4 => (x1, x2, x3, x4)

/-- Number of representations `Q(x1,x2,x3,x4) = n` inside the box
`{-2,-1,0,1,2}^4`.  For `n ≤ 4` this is the full representation number by
`Q0_coord_bounds_of_le_four` and `Q1_coord_bounds_of_le_four`. -/
def repCount (Q : ℤ → ℤ → ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  boxList.countP (fun p => Q p.1 p.2.1 p.2.2.1 p.2.2.2 = (n : ℤ))

set_option maxRecDepth 100000 in
theorem repCount_Q0_1 : repCount Q0 1 = 4 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_2 : repCount Q0 2 = 4 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_3 : repCount Q0 3 = 8 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_4 : repCount Q0 4 = 20 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_1 : repCount Q1 1 = 0 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_2 : repCount Q1 2 = 12 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_3 : repCount Q1 3 = 12 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_4 : repCount Q1 4 = 12 := by decide

/-! ## Difference coefficients and comparison with `f11` -/

/-- Difference of theta coefficients `r_Q0(n) - r_Q1(n)` for `n ≤ 4`. -/
def thetaDiff (n : ℕ) : ℤ :=
  (repCount Q0 n : ℤ) - (repCount Q1 n : ℤ)

/-- Normalized difference `(r_Q0(n) - r_Q1(n)) / 4`. -/
def normalizedDiff (n : ℕ) : ℚ :=
  ((repCount Q0 n : ℚ) - (repCount Q1 n : ℚ)) / 4

/-- The first four coefficients of `f11(τ) = η(τ)² η(11τ)²`:
`q - 2q² - q³ + 2q⁴ + ...`. -/
def f11Leading (n : ℕ) : ℤ :=
  match n with
  | 1 => 1
  | 2 => -2
  | 3 => -1
  | 4 => 2
  | _ => 0

theorem thetaDiff_values :
    thetaDiff 1 = 4 ∧ thetaDiff 2 = -8 ∧
      thetaDiff 3 = -4 ∧ thetaDiff 4 = 8 := by
  simp [thetaDiff, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3, repCount_Q0_4,
    repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem normalizedDiff_values :
    normalizedDiff 1 = 1 ∧ normalizedDiff 2 = -2 ∧
      normalizedDiff 3 = -1 ∧ normalizedDiff 4 = 2 := by
  have h1 : normalizedDiff 1 = 1 := by
    simp [normalizedDiff, repCount_Q0_1, repCount_Q1_1]
  have h2 : normalizedDiff 2 = -2 := by
    simp [normalizedDiff, repCount_Q0_2, repCount_Q1_2]
    norm_num
  have h3 : normalizedDiff 3 = -1 := by
    simp [normalizedDiff, repCount_Q0_3, repCount_Q1_3]
    norm_num
  have h4 : normalizedDiff 4 = 2 := by
    simp [normalizedDiff, repCount_Q0_4, repCount_Q1_4]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

theorem normalizedDiff_eq_f11Leading :
    normalizedDiff 1 = (f11Leading 1 : ℚ) ∧
      normalizedDiff 2 = (f11Leading 2 : ℚ) ∧
      normalizedDiff 3 = (f11Leading 3 : ℚ) ∧
      normalizedDiff 4 = (f11Leading 4 : ℚ) := by
  have h := normalizedDiff_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; norm_num [f11Leading]
  · rw [h.2.1]; norm_num [f11Leading]
  · rw [h.2.2.1]; norm_num [f11Leading]
  · rw [h.2.2.2]; norm_num [f11Leading]

/-! ## Formal common-Eisenstein / common-residue cancellation -/

/-- Formal cancellation of a common coefficient function `E` in the two theta
series `Θ_Q0 = E + (8/5) f` and `Θ_Q1 = E - (12/5) f`: the difference is
`4 f`.  This is purely algebraic; it does not assert the analytic Eisenstein
decomposition. -/
theorem common_eisenstein_cancellation (E f : ℕ → ℂ) (n : ℕ) :
    (E n + (8 / 5 : ℂ) * f n) - (E n - (12 / 5 : ℂ) * f n) =
      4 * f n := by
  ring

/-- The nontrivial character of the class group `C_2` of a maximal order of
class number 2: `χ(0) = 1`, `χ(1) = -1`. -/
def classChar2 : Fin 2 → ℂ
  | 0 => 1
  | 1 => -1

lemma classChar2_sum_zero : (∑ t : Fin 2, classChar2 t) = 0 := by
  simp [classChar2, Fin.sum_univ_two]

/-- Character-weighted common pole residue over the two classes:
`χ(0) R + χ(1) R = R - R = 0`. -/
noncomputable def classResidue (R : ℂ) : ℂ :=
  ∑ t : Fin 2, classChar2 t * R

theorem classResidue_zero (R : ℂ) : classResidue R = 0 := by
  simp [classResidue, classChar2, Fin.sum_univ_two]

/-- Explicit form of `shared_pole_residue_cancellation`: `1 * R + (-1) * R = 0`. -/
theorem shared_pole_residue_cancellation (R : ℂ) :
    (1 : ℂ) * R + (-1 : ℂ) * R = 0 := by
  ring

end BerggrenZeta.QuaternionX011
