import Mathlib

/-!
# Quaternary norm forms `Q14_0`, `Q14_1` for the level-14 Eichler order

This module formalizes the finite, exact part of the Round-31 `H3B` computation
for the definite quaternion algebra `B = (-1,-1)` ramified at `{2, ∞}` and the
Eichler order `O_14` of level `7`, reduced discriminant `14`.

The two explicit integral quaternary positive-definite quadratic forms are
the LLL-reduced norm forms of the two theta classes of right ideals in
`O_14` (raw forms in `experiments/output_round31_gkp_lossy.txt`):

```
Q0(x1,x2,x3,x4) = x1² + x2² + 5x3² + 5x4² - x1*x2 + x1*x3 - x1*x4 + 4*x3*x4
Q1(x1,x2,x3,x4) = 2x1² + 2x2² + 3x3² + 3x4² + 2x1*x2
                    - 2x1*x3 - 2x1*x4 - 2x2*x3 + 3x3*x4
```

`Q0` is the principal class and `Q1` is the nonprincipal class.  The
Eichler-order Gram determinant is `det(G14) = 49/4 = 14^2/16`; the two
integral forms above are unimodularly equivalent to the raw ideals of norm 3.

## Formalized content

1. **Positive-definiteness via exact sum-of-squares completions.**
   * `twelve_mul_Q0` / `twelve_mul_Q0R`:
     `12 Q0 = 3(2x1 - x2 + x3 - x4)² + (3x2 + x3 - x4)²
              + 14(2x3 + x4)² + 42 x4²`.
   * `twelve_mul_Q1` / `twelve_mul_Q1R`:
     `12 Q1 = 6(2x1 + x2 - x3 - x4)² + 2(3x2 - x3 + x4)²
              + 7(2x3 + x4)² + 21 x4²`.
   * Consequences: `Q0_nonneg`, `Q1_nonneg`, `Q0R_nonneg`, `Q1R_nonneg`,
     `Q0_eq_zero_iff`, `Q1_eq_zero_iff`, `Q0R_pos`, `Q1R_pos`,
     `Q0_pos_of_ne_zero`, `Q1_pos_of_ne_zero`.
2. **Schur-complement coordinate bounds.**
   * `seven_mul_x1_sq_le_twelve_mul_Q0 : 7 x1² ≤ 12 Q0`, certified by
     `60 Q0 - 35 x1² = (5x1-6x2+6x3-6x4)² + 6(2x2+3x3-3x4)² + 210(x3+x4)²`.
   * `seven_mul_x1_sq_le_six_mul_Q1 : 7 x1² ≤ 6 Q1`, certified by
     `60 Q1 - 70 x1² = 2(5x1+6x2-6x3-6x4)² + 3(4x2+x3+6x4)² + 105 x3²`.
   * `Q0_coord_bounds_of_le_four` and `Q1_coord_bounds_of_le_four`: every
     integer representation of `n ≤ 4` has coordinates in `{-2,-1,0,1,2}`.
3. **Exact representation counts at `n = 1,2,3,4`** (`repCount` over the box
   `{-2,-1,0,1,2}^4`):
   * `repCount_Q0_1 : repCount Q0 1 = 6`,
     `repCount_Q0_2 : repCount Q0 2 = 0`,
     `repCount_Q0_3 : repCount Q0 3 = 6`,
     `repCount_Q0_4 : repCount Q0 4 = 6`;
   * `repCount_Q1_1 : repCount Q1 1 = 0`,
     `repCount_Q1_2 : repCount Q1 2 = 6`,
     `repCount_Q1_3 : repCount Q1 3 = 18`,
     `repCount_Q1_4 : repCount Q1 4 = 0`.
4. **Difference and `f14 = η(τ)η(2τ)η(7τ)η(14τ)`.**
   * `thetaDiff n = r_Q0(n) - r_Q1(n)` and
     `normalizedDiff n = (r_Q0(n) - r_Q1(n)) / 6`.
   * `thetaDiff_values`:
     `(thetaDiff 1, thetaDiff 2, thetaDiff 3, thetaDiff 4) = (6,-6,-12,6)`,
     so `Θ(Q0) - Θ(Q1) = 6 f14` at `n = 1..4`
     (`thetaDiff_eq_six_mul_f14Leading`), with the exact constant `6` found in
     Round 31 (the parity-forced multiple, not `1`).
   * `normalizedDiff_values`:
     `(normalizedDiff 1, normalizedDiff 2, normalizedDiff 3, normalizedDiff 4)
       = (1,-1,-2,1)`,
     matching `f14(τ) = η(τ)η(2τ)η(7τ)η(14τ) = q - q² - 2q³ + q⁴ + ...`
     (`normalizedDiff_eq_f14Leading`).
5. **Formal common-Eisenstein cancellation.**  For abstract coefficient
   functions `E` (common Eisenstein part) and `f`:
   `(E n + 3 f n) - (E n - 3 f n) = 6 f n`
   (`common_eisenstein_cancellation`).  The class-number-two residue model
   `classChar2 = [1,-1]`, `classChar2_sum_zero`, `classResidue_zero`, and
   `shared_pole_residue_cancellation : 1*R + (-1)*R = 0` record the finite
   character cancellation of the common residue.

## Honest scope / analytic gap

Only the finite algebraic and finite-enumeration statements above are
formalized.  The analytic/modular statements from
`experiments/pythagorean_zeta_round31_gkp_lossy.py` and
`round31/track3-gkp-loss.md` are **not** formalized here: neither theta-series
modularity, nor the all-`n` identity `Θ(Q0) - Θ(Q1) = 6 f14`, nor the exact
Eisenstein decomposition `Θ(Q0) = E14 + 3 f14`, `Θ(Q1) = E14 - 3 f14`, nor
the identification of the common residue at `s = 1`.  The common-term lemma is
purely algebraic.
-/

namespace BerggrenZeta.QuaternionX014

open scoped BigOperators

/-! ## The two integral quaternary forms -/

/-- Principal class norm form `Q14_0`. -/
def Q0 (x1 x2 x3 x4 : ℤ) : ℤ :=
  x1 ^ 2 + x2 ^ 2 + 5 * x3 ^ 2 + 5 * x4 ^ 2 - x1 * x2 + x1 * x3 - x1 * x4 + 4 * x3 * x4

/-- Nonprincipal class norm form `Q14_1`. -/
def Q1 (x1 x2 x3 x4 : ℤ) : ℤ :=
  2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x3 ^ 2 + 3 * x4 ^ 2 + 2 * x1 * x2 -
    2 * x1 * x3 - 2 * x1 * x4 - 2 * x2 * x3 + 3 * x3 * x4

/-- Real version of `Q0` on `ℝ^4`. -/
def Q0R (x1 x2 x3 x4 : ℝ) : ℝ :=
  x1 ^ 2 + x2 ^ 2 + 5 * x3 ^ 2 + 5 * x4 ^ 2 - x1 * x2 + x1 * x3 - x1 * x4 + 4 * x3 * x4

/-- Real version of `Q1` on `ℝ^4`. -/
def Q1R (x1 x2 x3 x4 : ℝ) : ℝ :=
  2 * x1 ^ 2 + 2 * x2 ^ 2 + 3 * x3 ^ 2 + 3 * x4 ^ 2 + 2 * x1 * x2 -
    2 * x1 * x3 - 2 * x1 * x4 - 2 * x2 * x3 + 3 * x3 * x4

/-! ## Sum-of-squares completions -/

lemma twelve_mul_Q0 (x1 x2 x3 x4 : ℤ) :
    12 * Q0 x1 x2 x3 x4 =
      3 * (2 * x1 - x2 + x3 - x4) ^ 2 + (3 * x2 + x3 - x4) ^ 2 +
        14 * (2 * x3 + x4) ^ 2 + 42 * x4 ^ 2 := by
  unfold Q0
  ring

lemma twelve_mul_Q1 (x1 x2 x3 x4 : ℤ) :
    12 * Q1 x1 x2 x3 x4 =
      6 * (2 * x1 + x2 - x3 - x4) ^ 2 + 2 * (3 * x2 - x3 + x4) ^ 2 +
        7 * (2 * x3 + x4) ^ 2 + 21 * x4 ^ 2 := by
  unfold Q1
  ring

lemma twelve_mul_Q0R (x1 x2 x3 x4 : ℝ) :
    12 * Q0R x1 x2 x3 x4 =
      3 * (2 * x1 - x2 + x3 - x4) ^ 2 + (3 * x2 + x3 - x4) ^ 2 +
        14 * (2 * x3 + x4) ^ 2 + 42 * x4 ^ 2 := by
  unfold Q0R
  ring

lemma twelve_mul_Q1R (x1 x2 x3 x4 : ℝ) :
    12 * Q1R x1 x2 x3 x4 =
      6 * (2 * x1 + x2 - x3 - x4) ^ 2 + 2 * (3 * x2 - x3 + x4) ^ 2 +
        7 * (2 * x3 + x4) ^ 2 + 21 * x4 ^ 2 := by
  unfold Q1R
  ring

/-! ## Positive-definiteness -/

lemma Q0_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q0 x1 x2 x3 x4 := by
  have h := twelve_mul_Q0 x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ), sq_nonneg (3 * x2 + x3 - x4 : ℤ),
    sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q1_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q1 x1 x2 x3 x4 := by
  have h := twelve_mul_Q1 x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ), sq_nonneg (3 * x2 - x3 + x4 : ℤ),
    sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q0R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q0R x1 x2 x3 x4 := by
  have h := twelve_mul_Q0R x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4), sq_nonneg (3 * x2 + x3 - x4),
    sq_nonneg (2 * x3 + x4), sq_nonneg x4]

lemma Q1R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q1R x1 x2 x3 x4 := by
  have h := twelve_mul_Q1R x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4), sq_nonneg (3 * x2 - x3 + x4),
    sq_nonneg (2 * x3 + x4), sq_nonneg x4]

lemma Q0_eq_zero_iff (x1 x2 x3 x4 : ℤ) :
    Q0 x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := twelve_mul_Q0 x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 - x2 + x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ), sq_nonneg (3 * x2 + x3 - x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hB : (3 * x2 + x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ), sq_nonneg (3 * x2 + x3 - x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hC : (2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ), sq_nonneg (3 * x2 + x3 - x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hD : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ), sq_nonneg (3 * x2 + x3 - x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hC' : 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 3 * x2 + x3 - x4 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 - x2 + x3 - x4 = 0 := sq_eq_zero_iff.mp hA
    refine ⟨?_, ?_, ?_, hx4⟩
    · omega
    · omega
    · omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q0]

lemma Q1_eq_zero_iff (x1 x2 x3 x4 : ℤ) :
    Q1 x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := twelve_mul_Q1 x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 + x2 - x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ), sq_nonneg (3 * x2 - x3 + x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hB : (3 * x2 - x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ), sq_nonneg (3 * x2 - x3 + x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hC : (2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ), sq_nonneg (3 * x2 - x3 + x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hD : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ), sq_nonneg (3 * x2 - x3 + x4 : ℤ),
        sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hC' : 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 3 * x2 - x3 + x4 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 + x2 - x3 - x4 = 0 := sq_eq_zero_iff.mp hA
    refine ⟨?_, ?_, ?_, hx4⟩
    · omega
    · omega
    · omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num [Q1]

lemma Q0R_pos (x1 x2 x3 x4 : ℝ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q0R x1 x2 x3 x4 := by
  have hnonneg := Q0R_nonneg x1 x2 x3 x4
  have hne0 : Q0R x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have h := twelve_mul_Q0R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 - x2 + x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4), sq_nonneg (3 * x2 + x3 - x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hB : (3 * x2 + x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4), sq_nonneg (3 * x2 + x3 - x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hC : (2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4), sq_nonneg (3 * x2 + x3 - x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hD : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4), sq_nonneg (3 * x2 + x3 - x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hC' : 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 3 * x2 + x3 - x4 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 - x2 + x3 - x4 = 0 := sq_eq_zero_iff.mp hA
    have hx3 : x3 = 0 := by linarith
    have hx2 : x2 = 0 := by linarith
    have hx1 : x1 = 0 := by linarith
    rcases hne with h | h | h | h
    · exact h hx1
    · exact h hx2
    · exact h hx3
    · exact h hx4
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

lemma Q1R_pos (x1 x2 x3 x4 : ℝ)
    (hne : x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0) :
    0 < Q1R x1 x2 x3 x4 := by
  have hnonneg := Q1R_nonneg x1 x2 x3 x4
  have hne0 : Q1R x1 x2 x3 x4 ≠ 0 := by
    intro h0
    have h := twelve_mul_Q1R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 + x2 - x3 - x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4), sq_nonneg (3 * x2 - x3 + x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hB : (3 * x2 - x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4), sq_nonneg (3 * x2 - x3 + x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hC : (2 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4), sq_nonneg (3 * x2 - x3 + x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hD : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4), sq_nonneg (3 * x2 - x3 + x4),
        sq_nonneg (2 * x3 + x4), sq_nonneg x4]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hC' : 2 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 3 * x2 - x3 + x4 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 + x2 - x3 - x4 = 0 := sq_eq_zero_iff.mp hA
    have hx3 : x3 = 0 := by linarith
    have hx2 : x2 = 0 := by linarith
    have hx1 : x1 = 0 := by linarith
    rcases hne with h | h | h | h
    · exact h hx1
    · exact h hx2
    · exact h hx3
    · exact h hx4
  exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

lemma Q0_pos_of_ne_zero (x1 x2 x3 x4 : ℤ)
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

lemma Q1_pos_of_ne_zero (x1 x2 x3 x4 : ℤ)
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

/-! ## Schur-complement coordinate bounds -/

lemma seven_mul_x1_sq_le_twelve_mul_Q0 (x1 x2 x3 x4 : ℤ) :
    7 * x1 ^ 2 ≤ 12 * Q0 x1 x2 x3 x4 := by
  have hid : 60 * Q0 x1 x2 x3 x4 - 35 * x1 ^ 2 =
      (5 * x1 - 6 * x2 + 6 * x3 - 6 * x4) ^ 2 +
        6 * (2 * x2 + 3 * x3 - 3 * x4) ^ 2 + 210 * (x3 + x4) ^ 2 := by
    unfold Q0
    ring
  have hsq : 0 ≤ (5 * x1 - 6 * x2 + 6 * x3 - 6 * x4) ^ 2 +
      6 * (2 * x2 + 3 * x3 - 3 * x4) ^ 2 + 210 * (x3 + x4) ^ 2 := by
    nlinarith [sq_nonneg (5 * x1 - 6 * x2 + 6 * x3 - 6 * x4 : ℤ),
      sq_nonneg (2 * x2 + 3 * x3 - 3 * x4 : ℤ), sq_nonneg (x3 + x4 : ℤ)]
  nlinarith

lemma seven_mul_x1_sq_le_six_mul_Q1 (x1 x2 x3 x4 : ℤ) :
    7 * x1 ^ 2 ≤ 6 * Q1 x1 x2 x3 x4 := by
  have hid : 60 * Q1 x1 x2 x3 x4 - 70 * x1 ^ 2 =
      2 * (5 * x1 + 6 * x2 - 6 * x3 - 6 * x4) ^ 2 +
        3 * (4 * x2 + x3 + 6 * x4) ^ 2 + 105 * x3 ^ 2 := by
    unfold Q1
    ring
  have hsq : 0 ≤ 2 * (5 * x1 + 6 * x2 - 6 * x3 - 6 * x4) ^ 2 +
      3 * (4 * x2 + x3 + 6 * x4) ^ 2 + 105 * x3 ^ 2 := by
    nlinarith [sq_nonneg (5 * x1 + 6 * x2 - 6 * x3 - 6 * x4 : ℤ),
      sq_nonneg (4 * x2 + x3 + 6 * x4 : ℤ), sq_nonneg (x3 : ℤ)]
  nlinarith

/-! ## Completeness of the box `{-2,-1,0,1,2}^4` for `n ≤ 4` -/

lemma abs_le_of_sq_le_int {b k : ℤ} (hk : 0 ≤ k) (h : b ^ 2 ≤ k ^ 2) : |b| ≤ k := by
  apply abs_le_of_sq_le_sq
  · simpa using h
  · exact hk

lemma Q0_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q0 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : 3 * (2 * x1 - x2 + x3 - x4) ^ 2 + (3 * x2 + x3 - x4) ^ 2 +
      14 * (2 * x3 + x4) ^ 2 + 42 * x4 ^ 2 = 12 * (n : ℤ) := by
    have h12 := twelve_mul_Q0 x1 x2 x3 x4
    rw [h] at h12
    exact h12.symm
  have h12n : 12 * (n : ℤ) ≤ 48 := by omega
  have hC : 14 * (2 * x3 + x4) ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ),
      sq_nonneg (3 * x2 + x3 - x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have hB : (3 * x2 + x3 - x4) ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ),
      sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have hD : 42 * x4 ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 - x2 + x3 - x4 : ℤ),
      sq_nonneg (3 * x2 + x3 - x4 : ℤ), sq_nonneg (2 * x3 + x4 : ℤ)]
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x4 ≤ -2 := by omega
      nlinarith [sq_nonneg (x4 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x4 := by omega
      nlinarith [sq_nonneg (x4 - 2 : ℤ)]
  have hCabs : |2 * x3 + x4| ≤ (2 : ℤ) :=
    abs_le_of_sq_le_int (by norm_num) (by nlinarith : (2 * x3 + x4) ^ 2 ≤ (2 : ℤ) ^ 2)
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by
    have hClo := (abs_le.mp hCabs).1
    have hChi := (abs_le.mp hCabs).2
    constructor <;> omega
  have hBabs : |3 * x2 + x3 - x4| ≤ (6 : ℤ) := by
    rw [abs_le]
    constructor
    · by_contra hb
      have hb' : 3 * x2 + x3 - x4 ≤ -7 := by omega
      nlinarith [sq_nonneg (3 * x2 + x3 - x4 + 7 : ℤ)]
    · by_contra hb
      have hb' : 7 ≤ 3 * x2 + x3 - x4 := by omega
      nlinarith [sq_nonneg (3 * x2 + x3 - x4 - 7 : ℤ)]
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    have hBlo := (abs_le.mp hBabs).1
    have hBhi := (abs_le.mp hBabs).2
    constructor <;> omega
  have h7 := seven_mul_x1_sq_le_twelve_mul_Q0 x1 x2 x3 x4
  rw [h] at h7
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x1 ≤ -3 := by omega
      nlinarith [sq_nonneg (x1 + 3 : ℤ)]
    · by_contra hx
      have hx' : 3 ≤ x1 := by omega
      nlinarith [sq_nonneg (x1 - 3 : ℤ)]
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, by omega, by omega, by omega, by omega⟩

lemma Q1_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q1 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : 6 * (2 * x1 + x2 - x3 - x4) ^ 2 + 2 * (3 * x2 - x3 + x4) ^ 2 +
      7 * (2 * x3 + x4) ^ 2 + 21 * x4 ^ 2 = 12 * (n : ℤ) := by
    have h12 := twelve_mul_Q1 x1 x2 x3 x4
    rw [h] at h12
    exact h12.symm
  have h12n : 12 * (n : ℤ) ≤ 48 := by omega
  have hC : 7 * (2 * x3 + x4) ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ),
      sq_nonneg (3 * x2 - x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have hB : 2 * (3 * x2 - x3 + x4) ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ),
      sq_nonneg (2 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have hD : 21 * x4 ^ 2 ≤ 48 := by
    nlinarith [sq_nonneg (2 * x1 + x2 - x3 - x4 : ℤ),
      sq_nonneg (3 * x2 - x3 + x4 : ℤ), sq_nonneg (2 * x3 + x4 : ℤ)]
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x4 ≤ -2 := by omega
      nlinarith [sq_nonneg (x4 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x4 := by omega
      nlinarith [sq_nonneg (x4 - 2 : ℤ)]
  have hCabs : |2 * x3 + x4| ≤ (3 : ℤ) := by
    rw [abs_le]
    constructor
    · by_contra hb
      have hb' : 2 * x3 + x4 ≤ -4 := by omega
      nlinarith [sq_nonneg (2 * x3 + x4 + 4 : ℤ)]
    · by_contra hb
      have hb' : 4 ≤ 2 * x3 + x4 := by omega
      nlinarith [sq_nonneg (2 * x3 + x4 - 4 : ℤ)]
  have hx3 : -2 ≤ x3 ∧ x3 ≤ 2 := by
    have hClo := (abs_le.mp hCabs).1
    have hChi := (abs_le.mp hCabs).2
    constructor <;> omega
  have hBabs : |3 * x2 - x3 + x4| ≤ (5 : ℤ) := by
    rw [abs_le]
    constructor
    · by_contra hb
      have hb' : 3 * x2 - x3 + x4 ≤ -6 := by omega
      nlinarith [sq_nonneg (3 * x2 - x3 + x4 + 6 : ℤ)]
    · by_contra hb
      have hb' : 6 ≤ 3 * x2 - x3 + x4 := by omega
      nlinarith [sq_nonneg (3 * x2 - x3 + x4 - 6 : ℤ)]
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    have hBlo := (abs_le.mp hBabs).1
    have hBhi := (abs_le.mp hBabs).2
    constructor <;> omega
  have h7 := seven_mul_x1_sq_le_six_mul_Q1 x1 x2 x3 x4
  rw [h] at h7
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x1 ≤ -2 := by omega
      nlinarith [sq_nonneg (x1 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x1 := by omega
      nlinarith [sq_nonneg (x1 - 2 : ℤ)]
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, by omega, by omega⟩

/-! ## Finite representation counts -/

def boxCoords : List ℤ := [-2, -1, 0, 1, 2]

def boxList : List (ℤ × ℤ × ℤ × ℤ) :=
  boxCoords.flatMap fun x1 =>
    boxCoords.flatMap fun x2 =>
      boxCoords.flatMap fun x3 =>
        boxCoords.map fun x4 => (x1, x2, x3, x4)

def repCount (Q : ℤ → ℤ → ℤ → ℤ → ℤ) (n : ℕ) : ℕ :=
  boxList.countP (fun p => Q p.1 p.2.1 p.2.2.1 p.2.2.2 = (n : ℤ))

set_option maxRecDepth 100000 in
theorem repCount_Q0_1 : repCount Q0 1 = 6 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_2 : repCount Q0 2 = 0 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_3 : repCount Q0 3 = 6 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_4 : repCount Q0 4 = 6 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_1 : repCount Q1 1 = 0 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_2 : repCount Q1 2 = 6 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_3 : repCount Q1 3 = 18 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_4 : repCount Q1 4 = 0 := by decide

/-! ## Difference coefficients and comparison with `f14` -/

def thetaDiff (n : ℕ) : ℤ :=
  (repCount Q0 n : ℤ) - (repCount Q1 n : ℤ)

def normalizedDiff (n : ℕ) : ℚ :=
  ((repCount Q0 n : ℚ) - (repCount Q1 n : ℚ)) / 6

def f14Leading (n : ℕ) : ℤ :=
  match n with
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => 1
  | _ => 0

theorem thetaDiff_values :
    thetaDiff 1 = 6 ∧ thetaDiff 2 = -6 ∧
      thetaDiff 3 = -12 ∧ thetaDiff 4 = 6 := by
  simp [thetaDiff, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3, repCount_Q0_4,
    repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem thetaDiff_eq_six_mul_f14Leading :
    thetaDiff 1 = 6 * f14Leading 1 ∧ thetaDiff 2 = 6 * f14Leading 2 ∧
      thetaDiff 3 = 6 * f14Leading 3 ∧ thetaDiff 4 = 6 * f14Leading 4 := by
  simp [thetaDiff, f14Leading, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3,
    repCount_Q0_4, repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem normalizedDiff_values :
    normalizedDiff 1 = 1 ∧ normalizedDiff 2 = -1 ∧
      normalizedDiff 3 = -2 ∧ normalizedDiff 4 = 1 := by
  norm_num [normalizedDiff, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3,
    repCount_Q0_4, repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem normalizedDiff_eq_f14Leading :
    normalizedDiff 1 = (f14Leading 1 : ℚ) ∧
      normalizedDiff 2 = (f14Leading 2 : ℚ) ∧
      normalizedDiff 3 = (f14Leading 3 : ℚ) ∧
      normalizedDiff 4 = (f14Leading 4 : ℚ) := by
  have h := normalizedDiff_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; norm_num [f14Leading]
  · rw [h.2.1]; norm_num [f14Leading]
  · rw [h.2.2.1]; norm_num [f14Leading]
  · rw [h.2.2.2]; norm_num [f14Leading]

/-! ## Formal common-Eisenstein / common-residue cancellation -/

theorem common_eisenstein_cancellation (E f : ℕ → ℂ) (n : ℕ) :
    (E n + (3 : ℂ) * f n) - (E n - 3 * f n) = 6 * f n := by
  ring

def classChar2 : Fin 2 → ℂ
  | 0 => 1
  | 1 => -1

lemma classChar2_sum_zero : (∑ t : Fin 2, classChar2 t) = 0 := by
  simp [classChar2, Fin.sum_univ_two]

noncomputable def classResidue (R : ℂ) : ℂ :=
  ∑ t : Fin 2, classChar2 t * R

theorem classResidue_zero (R : ℂ) : classResidue R = 0 := by
  simp [classResidue, classChar2, Fin.sum_univ_two]

theorem shared_pole_residue_cancellation (R : ℂ) :
    (1 : ℂ) * R + (-1 : ℂ) * R = 0 := by
  ring

end BerggrenZeta.QuaternionX014
