import Mathlib

/-!
# Quaternary norm forms `Q15_0`, `Q15_1` for the level-15 Eichler order

This module formalizes the finite, exact part of the Round-31 `H3B` computation
for the definite quaternion algebra `B = (-1,-3)` ramified at `{3, ∞}` and the
Eichler order `O_15` of level `5`, reduced discriminant `15`.

The two explicit integral quaternary positive-definite quadratic forms are the
LLL-reduced norm forms of the two theta classes of right ideals in `O_15`
(raw forms in `experiments/output_round31_gkp_lossy.txt`, lines 303–320):

```
Q15_0(x1,x2,x3,x4) = x1² + x2² + 4x3² + 4x4² + x1*x4 - x2*x3
Q15_1(x1,x2,x3,x4) = 2x1² + 2x2² + 2x3² + 2x4² - x1*x2 + x3*x4
```

`Q15_0` is the principal class and `Q15_1` is the nonprincipal class.  The
Eichler-order Gram determinant is `det(G15) = 225/16 = 15^2/16`; the two
integral forms above are unimodularly equivalent to the raw norm-2 ideals.
In the code `Q15_0` and `Q15_1` are the definitions `Q0` and `Q1` (with
`abbrev` aliases carrying the full names).

## Formalized content

1. **Positive-definiteness via exact sum-of-squares completions.**
   * `four_mul_Q0` / `four_mul_Q0R`:
     `4 Q0 = (2x1 + x4)² + (2x2 - x3)² + 15 x3² + 15 x4²`.
   * `eight_mul_Q1` / `eight_mul_Q1R`:
     `8 Q1 = (4x1 - x2)² + 15 x2² + (4x3 + x4)² + 15 x4²`.
   * Consequences: `Q0_nonneg`, `Q1_nonneg`, `Q0R_nonneg`, `Q1R_nonneg`,
     `Q0_eq_zero_iff`, `Q1_eq_zero_iff`, `Q0R_pos`, `Q1R_pos`,
     `Q0_pos_of_ne_zero`, `Q1_pos_of_ne_zero`.
2. **Exact representation counts at `n = 1,2,3,4`** (`repCount` over the box
   `{-2,-1,0,1,2}^4`, which is complete for `n ≤ 4` by
   `Q0_coord_bounds_of_le_four` and `Q1_coord_bounds_of_le_four`):
   * `repCount_Q0_1 = 4`, `repCount_Q0_2 = 4`, `repCount_Q0_3 = 0`,
     `repCount_Q0_4 = 12`;
   * `repCount_Q1_1 = 0`, `repCount_Q1_2 = 8`, `repCount_Q1_3 = 4`,
     `repCount_Q1_4 = 16`.
3. **Difference and `f15 = η(τ)η(3τ)η(5τ)η(15τ)`.**
   * `thetaDiff n = r_Q0(n) - r_Q1(n)` and
     `normalizedDiff n = (r_Q0(n) - r_Q1(n)) / 4`.
   * `thetaDiff_values`:
     `(thetaDiff 1, thetaDiff 2, thetaDiff 3, thetaDiff 4) = (4,-4,-4,-4)`,
     so `Θ(Q15_0) - Θ(Q15_1) = 4 f15` at `n = 1..4`
     (`thetaDiff_eq_four_mul_f15Leading`), with the exact constant `4` found in
     Round 31 (the parity-forced multiple, not `1`).
   * `normalizedDiff_values`:
     `(normalizedDiff 1, normalizedDiff 2, normalizedDiff 3, normalizedDiff 4)
       = (1,-1,-1,-1)`,
     matching `f15(τ) = η(τ)η(3τ)η(5τ)η(15τ) = q - q² - q³ - q⁴ + ...`
     (`normalizedDiff_eq_f15Leading`).
4. **Formal common-Eisenstein cancellation.**  For abstract coefficient
   functions `E` (common Eisenstein part) and `f`:
   `(E n + 2 f n) - (E n - 2 f n) = 4 f n`
   (`common_eisenstein_cancellation`).  The class-number-two residue model
   `classChar2 = [1,-1]`, `classChar2_sum_zero`, `classResidue_zero`, and
   `shared_pole_residue_cancellation : 1*R + (-1)*R = 0` record the finite
   character cancellation of the common residue.  The order `O_15` has class
   number `2` (3 right ideals of norm `2`, two classes).

## Honest scope / analytic gap

Only the finite algebraic and finite-enumeration statements above are
formalized.  The analytic/modular statements from
`experiments/pythagorean_zeta_round31_gkp_lossy.py` and
`round31/track3-gkp-loss.md` are **not** formalized here: neither theta-series
modularity, nor the all-`n` identity `Θ(Q0) - Θ(Q1) = 4 f15`, nor the exact
Eisenstein decomposition `Θ(Q15_0) = E15 + 2 f15`,
`Θ(Q15_1) = E15 - 2 f15`, nor the identification of the common residue at
`s = 1`.  The common-term lemma is purely algebraic.
-/

namespace BerggrenZeta.QuaternionX015

open scoped BigOperators

/-! ## The two integral quaternary forms -/

/-- Principal class norm form `Q15_0`. -/
def Q0 (x1 x2 x3 x4 : ℤ) : ℤ :=
  x1 ^ 2 + x2 ^ 2 + 4 * x3 ^ 2 + 4 * x4 ^ 2 + x1 * x4 - x2 * x3

/-- Nonprincipal class norm form `Q15_1`. -/
def Q1 (x1 x2 x3 x4 : ℤ) : ℤ :=
  2 * x1 ^ 2 + 2 * x2 ^ 2 + 2 * x3 ^ 2 + 2 * x4 ^ 2 - x1 * x2 + x3 * x4

/-- Alias for the principal class norm form `Q15_0`. -/
abbrev Q15_0 := Q0

/-- Alias for the nonprincipal class norm form `Q15_1`. -/
abbrev Q15_1 := Q1

/-- Real version of `Q0` on `ℝ^4`. -/
def Q0R (x1 x2 x3 x4 : ℝ) : ℝ :=
  x1 ^ 2 + x2 ^ 2 + 4 * x3 ^ 2 + 4 * x4 ^ 2 + x1 * x4 - x2 * x3

/-- Real version of `Q1` on `ℝ^4`. -/
def Q1R (x1 x2 x3 x4 : ℝ) : ℝ :=
  2 * x1 ^ 2 + 2 * x2 ^ 2 + 2 * x3 ^ 2 + 2 * x4 ^ 2 - x1 * x2 + x3 * x4

/-! ## Sum-of-squares completions -/

lemma four_mul_Q0 (x1 x2 x3 x4 : ℤ) :
    4 * Q0 x1 x2 x3 x4 =
      (2 * x1 + x4) ^ 2 + (2 * x2 - x3) ^ 2 + 15 * x3 ^ 2 + 15 * x4 ^ 2 := by
  unfold Q0
  ring

lemma eight_mul_Q1 (x1 x2 x3 x4 : ℤ) :
    8 * Q1 x1 x2 x3 x4 =
      (4 * x1 - x2) ^ 2 + 15 * x2 ^ 2 + (4 * x3 + x4) ^ 2 + 15 * x4 ^ 2 := by
  unfold Q1
  ring

lemma four_mul_Q0R (x1 x2 x3 x4 : ℝ) :
    4 * Q0R x1 x2 x3 x4 =
      (2 * x1 + x4) ^ 2 + (2 * x2 - x3) ^ 2 + 15 * x3 ^ 2 + 15 * x4 ^ 2 := by
  unfold Q0R
  ring

lemma eight_mul_Q1R (x1 x2 x3 x4 : ℝ) :
    8 * Q1R x1 x2 x3 x4 =
      (4 * x1 - x2) ^ 2 + 15 * x2 ^ 2 + (4 * x3 + x4) ^ 2 + 15 * x4 ^ 2 := by
  unfold Q1R
  ring

/-! ## Positive-definiteness -/

lemma Q0_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q0 x1 x2 x3 x4 := by
  have h := four_mul_Q0 x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
    sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q1_nonneg (x1 x2 x3 x4 : ℤ) : 0 ≤ Q1 x1 x2 x3 x4 := by
  have h := eight_mul_Q1 x1 x2 x3 x4
  nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
    sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]

lemma Q0R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q0R x1 x2 x3 x4 := by
  have h := four_mul_Q0R x1 x2 x3 x4
  nlinarith [sq_nonneg (2 * x1 + x4), sq_nonneg (2 * x2 - x3),
    sq_nonneg x3, sq_nonneg x4]

lemma Q1R_nonneg (x1 x2 x3 x4 : ℝ) : 0 ≤ Q1R x1 x2 x3 x4 := by
  have h := eight_mul_Q1R x1 x2 x3 x4
  nlinarith [sq_nonneg (4 * x1 - x2), sq_nonneg x2,
    sq_nonneg (4 * x3 + x4), sq_nonneg x4]

lemma Q0_eq_zero_iff (x1 x2 x3 x4 : ℤ) :
    Q0 x1 x2 x3 x4 = 0 ↔ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  constructor
  · intro h0
    have h := four_mul_Q0 x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hB : (2 * x2 - x3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hC : (x3 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hD : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
        sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 2 * x2 - x3 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 + x4 = 0 := sq_eq_zero_iff.mp hA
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
    have hA : (4 * x1 - x2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
        sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hB : (x2 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
        sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hC : (4 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
        sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hD : (x4 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
        sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x4 : ℤ)]
    have hx2 : x2 = 0 := sq_eq_zero_iff.mp hB
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hA' : 4 * x1 - x2 = 0 := sq_eq_zero_iff.mp hA
    have hC' : 4 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    refine ⟨?_, hx2, ?_, hx4⟩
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
    have h := four_mul_Q0R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (2 * x1 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4), sq_nonneg (2 * x2 - x3),
        sq_nonneg x3, sq_nonneg x4]
    have hB : (2 * x2 - x3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4), sq_nonneg (2 * x2 - x3),
        sq_nonneg x3, sq_nonneg x4]
    have hC : x3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4), sq_nonneg (2 * x2 - x3),
        sq_nonneg x3, sq_nonneg x4]
    have hD : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x1 + x4), sq_nonneg (2 * x2 - x3),
        sq_nonneg x3, sq_nonneg x4]
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hx3 : x3 = 0 := sq_eq_zero_iff.mp hC
    have hB' : 2 * x2 - x3 = 0 := sq_eq_zero_iff.mp hB
    have hA' : 2 * x1 + x4 = 0 := sq_eq_zero_iff.mp hA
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
    have h := eight_mul_Q1R x1 x2 x3 x4
    rw [h0, mul_zero] at h
    have hA : (4 * x1 - x2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2), sq_nonneg x2,
        sq_nonneg (4 * x3 + x4), sq_nonneg x4]
    have hB : x2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2), sq_nonneg x2,
        sq_nonneg (4 * x3 + x4), sq_nonneg x4]
    have hC : (4 * x3 + x4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2), sq_nonneg x2,
        sq_nonneg (4 * x3 + x4), sq_nonneg x4]
    have hD : x4 ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x1 - x2), sq_nonneg x2,
        sq_nonneg (4 * x3 + x4), sq_nonneg x4]
    have hx2 : x2 = 0 := sq_eq_zero_iff.mp hB
    have hx4 : x4 = 0 := sq_eq_zero_iff.mp hD
    have hA' : 4 * x1 - x2 = 0 := sq_eq_zero_iff.mp hA
    have hC' : 4 * x3 + x4 = 0 := sq_eq_zero_iff.mp hC
    have hx1 : x1 = 0 := by linarith
    have hx3 : x3 = 0 := by linarith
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

/-! ## Completeness of the box `{-2,-1,0,1,2}^4` for `n ≤ 4` -/

lemma abs_le_of_sq_le_int {b k : ℤ} (hk : 0 ≤ k) (h : b ^ 2 ≤ k ^ 2) : |b| ≤ k := by
  apply abs_le_of_sq_le_sq
  · simpa using h
  · exact hk

lemma Q0_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q0 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : (2 * x1 + x4) ^ 2 + (2 * x2 - x3) ^ 2 +
      15 * x3 ^ 2 + 15 * x4 ^ 2 = 4 * (n : ℤ) := by
    have h4 := four_mul_Q0 x1 x2 x3 x4
    rw [h] at h4
    exact h4.symm
  have h4n : 4 * (n : ℤ) ≤ 16 := by omega
  have hA : (2 * x1 + x4) ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x2 - x3 : ℤ), sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have hB : (2 * x2 - x3) ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have hC : 15 * x3 ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have hD : 15 * x4 ^ 2 ≤ 16 := by
    nlinarith [sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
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
  have hAabs : |2 * x1 + x4| ≤ (4 : ℤ) :=
    abs_le_of_sq_le_int (by norm_num) (by nlinarith : (2 * x1 + x4) ^ 2 ≤ (4 : ℤ) ^ 2)
  have hBabs : |2 * x2 - x3| ≤ (4 : ℤ) :=
    abs_le_of_sq_le_int (by norm_num) (by nlinarith : (2 * x2 - x3) ^ 2 ≤ (4 : ℤ) ^ 2)
  have hAlo := (abs_le.mp hAabs).1
  have hAhi := (abs_le.mp hAabs).2
  have hBlo := (abs_le.mp hBabs).1
  have hBhi := (abs_le.mp hBabs).2
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by constructor <;> omega
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by constructor <;> omega
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, by omega, by omega, by omega, by omega⟩

lemma Q1_coord_bounds_of_le_four {x1 x2 x3 x4 : ℤ} {n : ℕ}
    (hn : n ≤ 4) (h : Q1 x1 x2 x3 x4 = (n : ℤ)) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -2 ≤ x3 ∧ x3 ≤ 2 ∧ -2 ≤ x4 ∧ x4 ≤ 2 := by
  have hsum : (4 * x1 - x2) ^ 2 + 15 * x2 ^ 2 +
      (4 * x3 + x4) ^ 2 + 15 * x4 ^ 2 = 8 * (n : ℤ) := by
    have h8 := eight_mul_Q1 x1 x2 x3 x4
    rw [h] at h8
    exact h8.symm
  have h8n : 8 * (n : ℤ) ≤ 32 := by omega
  have hA : (4 * x1 - x2) ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (x2 : ℤ), sq_nonneg (4 * x3 + x4 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have hB : 15 * x2 ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (4 * x3 + x4 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have hC : (4 * x3 + x4) ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have hD : 15 * x4 ^ 2 ≤ 32 := by
    nlinarith [sq_nonneg (4 * x1 - x2 : ℤ), sq_nonneg (x2 : ℤ),
      sq_nonneg (4 * x3 + x4 : ℤ)]
  have hx2 : -1 ≤ x2 ∧ x2 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x2 ≤ -2 := by omega
      nlinarith [sq_nonneg (x2 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x2 := by omega
      nlinarith [sq_nonneg (x2 - 2 : ℤ)]
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by
    constructor
    · by_contra hx
      have hx' : x4 ≤ -2 := by omega
      nlinarith [sq_nonneg (x4 + 2 : ℤ)]
    · by_contra hx
      have hx' : 2 ≤ x4 := by omega
      nlinarith [sq_nonneg (x4 - 2 : ℤ)]
  have hAabs : |4 * x1 - x2| ≤ (6 : ℤ) := by
    apply abs_le_of_sq_le_int (by norm_num)
    have h36 : (32 : ℤ) ≤ (6 : ℤ) ^ 2 := by norm_num
    exact hA.trans h36
  have hCabs : |4 * x3 + x4| ≤ (6 : ℤ) := by
    apply abs_le_of_sq_le_int (by norm_num)
    have h36 : (32 : ℤ) ≤ (6 : ℤ) ^ 2 := by norm_num
    exact hC.trans h36
  have hAlo := (abs_le.mp hAabs).1
  have hAhi := (abs_le.mp hAabs).2
  have hClo := (abs_le.mp hCabs).1
  have hChi := (abs_le.mp hCabs).2
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by constructor <;> omega
  have hx3 : -2 ≤ x3 ∧ x3 ≤ 2 := by constructor <;> omega
  exact ⟨hx1.1, hx1.2, by omega, by omega, hx3.1, hx3.2, by omega, by omega⟩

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
theorem repCount_Q0_1 : repCount Q0 1 = 4 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_2 : repCount Q0 2 = 4 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_3 : repCount Q0 3 = 0 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q0_4 : repCount Q0 4 = 12 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_1 : repCount Q1 1 = 0 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_2 : repCount Q1 2 = 8 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_3 : repCount Q1 3 = 4 := by decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_4 : repCount Q1 4 = 16 := by decide

/-! ## Difference coefficients and comparison with `f15` -/

def thetaDiff (n : ℕ) : ℤ :=
  (repCount Q0 n : ℤ) - (repCount Q1 n : ℤ)

def normalizedDiff (n : ℕ) : ℚ :=
  ((repCount Q0 n : ℚ) - (repCount Q1 n : ℚ)) / 4

/-- The first four coefficients of `f15(τ) = η(τ)η(3τ)η(5τ)η(15τ)`:
`q - q² - q³ - q⁴ + ...`. -/
def f15Leading (n : ℕ) : ℤ :=
  match n with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => -1
  | _ => 0

theorem thetaDiff_values :
    thetaDiff 1 = 4 ∧ thetaDiff 2 = -4 ∧
      thetaDiff 3 = -4 ∧ thetaDiff 4 = -4 := by
  simp [thetaDiff, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3, repCount_Q0_4,
    repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem thetaDiff_eq_four_mul_f15Leading :
    thetaDiff 1 = 4 * f15Leading 1 ∧ thetaDiff 2 = 4 * f15Leading 2 ∧
      thetaDiff 3 = 4 * f15Leading 3 ∧ thetaDiff 4 = 4 * f15Leading 4 := by
  simp [thetaDiff, f15Leading, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3,
    repCount_Q0_4, repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem normalizedDiff_values :
    normalizedDiff 1 = 1 ∧ normalizedDiff 2 = -1 ∧
      normalizedDiff 3 = -1 ∧ normalizedDiff 4 = -1 := by
  norm_num [normalizedDiff, repCount_Q0_1, repCount_Q0_2, repCount_Q0_3,
    repCount_Q0_4, repCount_Q1_1, repCount_Q1_2, repCount_Q1_3, repCount_Q1_4]

theorem normalizedDiff_eq_f15Leading :
    normalizedDiff 1 = (f15Leading 1 : ℚ) ∧
      normalizedDiff 2 = (f15Leading 2 : ℚ) ∧
      normalizedDiff 3 = (f15Leading 3 : ℚ) ∧
      normalizedDiff 4 = (f15Leading 4 : ℚ) := by
  have h := normalizedDiff_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]; norm_num [f15Leading]
  · rw [h.2.1]; norm_num [f15Leading]
  · rw [h.2.2.1]; norm_num [f15Leading]
  · rw [h.2.2.2]; norm_num [f15Leading]

/-! ## Formal common-Eisenstein / common-residue cancellation -/

theorem common_eisenstein_cancellation (E f : ℕ → ℂ) (n : ℕ) :
    (E n + (2 : ℂ) * f n) - (E n - 2 * f n) = 4 * f n := by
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

end BerggrenZeta.QuaternionX015
