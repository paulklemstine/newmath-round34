import BerggrenZeta.SymplecticHermiteLadder
import BerggrenZeta.QuaternionX011
import BerggrenZeta.QuaternionX014
import BerggrenZeta.QuaternionX015

/-!
# Norm-reduction and Cauchy–Schwarz bounds for quaternary forms

This module formalizes explicit, overflow-safe integer inequalities for
positive-definite integral quaternary forms represented by symmetric Gram
matrices, together with the Cauchy–Schwarz inner-product bound and coordinate
bounds for the level-15 forms `Q15_0`, `Q15_1` of
`BerggrenZeta/QuaternionX015.lean`.

## Main results

1. **Cauchy–Schwarz for integer vectors.**
   For `x y : Fin n → ℤ`, with
   `dotZ x y = ∑ i, x i * y i` and `sqNormZ x = ∑ i, x i ^ 2`,
   * `cauchy_schwarz_sq : (dotZ x y)^2 ≤ sqNormZ x * sqNormZ y`
     (Mathlib's `Finset.sum_mul_sq_le_sq_mul_sq`).

2. **Symmetric Gram forms and a reduction step.**
   For `G : Matrix (Fin n) (Fin n) ℤ`, define
   `bilin G x y = x ⬝ᵥ (G *ᵥ y)` and `qform G x = bilin G x x`.
   * `normSq_eq_qform`: this agrees definitionally with
     `BerggrenZeta.SymplecticHermiteLadder.normSq`.
   * `bilin_swap`: `bilin G x y = bilin G y x` for symmetric `G`.
   * `qform_add`, `qform_sub`:
     `qform G (x + y) = qform G x + 2 * bilin G x y + qform G y`
     and
     `qform G (x - y) = qform G x - 2 * bilin G x y + qform G y`.
   * `reduction_step_le` (the reduction step inequality):
     if `qform G y ≤ 2 * bilin G x y`, then
     `qform G (x - y) ≤ qform G x`.
   * `qform_subScaled` and `reduction_step_mul_le`: the same exact identity
     and inequality for an arbitrary integer multiple `x - k y`:
     `qform G (subScaled x y k) = qform G x - 2*k*bilin G x y + k^2*qform G y`.
   * `gramD4_symmetric` and `gramD4_reduction_step` instantiate the abstract
     theorem on the explicit `D₄` Gram matrix of `SymplecticHermiteLadder`.

3. **Integer Gram matrices of the level-15 forms.**
   * `gram4Q0`: symmetric integral `4 × 4` matrix with
     `qform gram4Q0 x = 4 * Q15_0 x`, symmetric by `gram4Q0_symmetric`;
     `gram4Q0_reduction_step` is its reduction inequality.
   * `gram8Q1`: symmetric integral `4 × 4` matrix with
     `qform gram8Q1 x = 8 * Q15_1 x`, symmetric by `gram8Q1_symmetric`;
     `gram8Q1_reduction_step` is its reduction inequality.
   * `qform_gram4Q0_nonneg`, `qform_gram8Q1_nonneg` follow from the
     sum-of-squares positive definiteness in `QuaternionX015`.

4. **Explicit coordinate bounds for `Q15_0`, `Q15_1`.**
   * `Q15_0_coord_sq_bounds`:
     `15 x1² ≤ 16 Q0`, `15 x2² ≤ 16 Q0`, `15 x3² ≤ 4 Q0`,
     `15 x4² ≤ 4 Q0`.
   * `Q15_1_coord_sq_bounds`:
     `15 xi² ≤ 8 Q1` for `i = 1,2,3,4`.
   * General bound `N`:
     `Q15_0_coord_sq_le_of_le` gives
     `15 x1², 15 x2² ≤ 16 N` and `15 x3², 15 x4² ≤ 4 N` whenever
     `Q0 x ≤ N`; `Q15_1_coord_sq_le_of_le` gives `15 xi² ≤ 8 N`.
   * Concrete `N ≤ 4` absolute bounds:
     `Q15_0_coord_abs_le_of_le_four : |x1|,|x2| ≤ 2, |x3|,|x4| ≤ 1`;
     `Q15_1_coord_abs_le_of_le_four : |xi| ≤ 1` for all four coordinates.
     The general integer helpers `abs_le_two_of_fifteen_mul_sq_le_sixtyfour`,
     `abs_le_one_of_fifteen_mul_sq_le_thirtytwo`,
     `abs_le_one_of_fifteen_mul_sq_le_sixteen` are division-free.

## Scope and SQIsign relevance

Everything proved here is exact integer arithmetic: no floating point, no
square roots and no division in the final bounds.  In isogeny-based
cryptography (SQIsign and its quaternion-order arithmetic), one repeatedly
reduces vectors in positive-definite quaternary norm forms attached to
orders in definite quaternion algebras.  The exact identities above give:
(a) the classical Cauchy–Schwarz discriminant bound for lattice vectors,
(b) a certified reduction step `x ↦ x - y` (and `x - k y`) that cannot
increase the norm when the projection condition `qform G y ≤ 2 * bilin G x y`
holds, and (c) explicit coordinate boxes for enumerating and representing
short vectors without overflow.  This module does not formalize SQIsign
itself, nor any cryptographic algorithm or security claim; the link is the
norm-reduction mechanism only.
-/

namespace BerggrenZeta.QuaternionNormBounds

open scoped BigOperators
open Matrix

/-! ## Cauchy–Schwarz for integer vectors -/

/-- Standard integer dot product on `ℤ^n`. -/
def dotZ {n : ℕ} (x y : Fin n → ℤ) : ℤ := ∑ i, x i * y i

/-- Standard integer squared norm on `ℤ^n`. -/
def sqNormZ {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ i, x i ^ 2

/-- Cauchy–Schwarz in squared form: `(x·y)² ≤ (x·x)(y·y)` for `x y : ℤ^n`. -/
theorem cauchy_schwarz_sq {n : ℕ} (x y : Fin n → ℤ) :
    (dotZ x y) ^ 2 ≤ sqNormZ x * sqNormZ y := by
  simpa [dotZ, sqNormZ] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) x y)

/-! ## Symmetric Gram forms and reduction step -/

/-- Bilinear form associated to a Gram matrix `G`. -/
def bilin {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : ℤ :=
  x ⬝ᵥ (G *ᵥ y)

/-- Quadratic form `x ↦ xᵀ G x` associated to a Gram matrix `G`. -/
def qform {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ :=
  bilin G x x

/-- The Gram form agrees with `SymplecticHermiteLadder.normSq`. -/
lemma normSq_eq_qform {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    BerggrenZeta.SymplecticHermiteLadder.normSq G x = qform G x := rfl

/-- A symmetric Gram matrix gives a symmetric bilinear form. -/
lemma bilin_swap {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : ∀ i j, G i j = G j i)
    (x y : Fin n → ℤ) : bilin G x y = bilin G y x := by
  simp only [bilin, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG i j]
  ring

/-- Quadratic expansion of `qform G (x + y)`. -/
lemma qform_add {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : ∀ i j, G i j = G j i)
    (x y : Fin n → ℤ) :
    qform G (x + y) = qform G x + 2 * bilin G x y + qform G y := by
  have h1 : bilin G (x + y) (x + y) = bilin G x (x + y) + bilin G y (x + y) := by
    simp only [bilin, add_dotProduct]
  rw [qform, h1]
  have h2 : bilin G x (x + y) = qform G x + bilin G x y := by
    simp only [bilin, qform, dotProduct_add, Matrix.mulVec_add]
  have h3 : bilin G y (x + y) = bilin G y x + bilin G y y := by
    simp only [bilin, dotProduct_add, Matrix.mulVec_add]
  have h4 : bilin G y x = bilin G x y := bilin_swap hG y x
  rw [h2, h3, h4]
  change qform G x + bilin G x y + (bilin G x y + qform G y) =
    qform G x + 2 * bilin G x y + qform G y
  ring

/-- Quadratic expansion of `qform G (x - y)`. -/
lemma qform_sub {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : ∀ i j, G i j = G j i)
    (x y : Fin n → ℤ) :
    qform G (x - y) = qform G x - 2 * bilin G x y + qform G y := by
  have h1 : bilin G (x - y) (x - y) = bilin G x (x - y) - bilin G y (x - y) := by
    simp only [bilin, sub_dotProduct]
  rw [qform, h1]
  have h2 : bilin G x (x - y) = qform G x - bilin G x y := by
    simp only [bilin, qform, dotProduct_sub, Matrix.mulVec_sub]
  have h3 : bilin G y (x - y) = bilin G y x - bilin G y y := by
    simp only [bilin, dotProduct_sub, Matrix.mulVec_sub]
  have h4 : bilin G y x = bilin G x y := bilin_swap hG y x
  rw [h2, h3, h4]
  change qform G x - bilin G x y - (bilin G x y - qform G y) =
    qform G x - 2 * bilin G x y + qform G y
  ring

/-- **Reduction step inequality.**  If `qform G y ≤ 2 * bilin G x y`, then
subtracting `y` from `x` does not increase the quadratic form. -/
theorem reduction_step_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : ∀ i j, G i j = G j i) (x y : Fin n → ℤ)
    (h : qform G y ≤ 2 * bilin G x y) :
    qform G (x - y) ≤ qform G x := by
  have hsub := qform_sub hG x y
  linarith

/-- Integer vector `x - k y`. -/
def subScaled {n : ℕ} (x y : Fin n → ℤ) (k : ℤ) : Fin n → ℤ :=
  fun i => x i - k * y i

lemma bilin_smul_first {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (y z : Fin n → ℤ) (k : ℤ) :
    bilin G (k • y) z = k * bilin G y z := by
  simp only [bilin, smul_dotProduct, smul_eq_mul]

lemma bilin_smul_second {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (k : ℤ) :
    bilin G x (k • y) = k * bilin G x y := by
  simp only [bilin, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma qform_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (k : ℤ) :
    qform G (k • y) = k ^ 2 * qform G y := by
  simp only [qform, bilin_smul_first, bilin_smul_second]
  ring

lemma subScaled_eq {n : ℕ} (x y : Fin n → ℤ) (k : ℤ) :
    subScaled x y k = x - k • y := by
  funext i
  simp [subScaled]

/-- Exact expansion of the scaled reduction `x - k y`. -/
lemma qform_subScaled {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : ∀ i j, G i j = G j i) (x y : Fin n → ℤ) (k : ℤ) :
    qform G (subScaled x y k) = qform G x - 2 * k * bilin G x y + k ^ 2 * qform G y := by
  rw [subScaled_eq, qform_sub hG, qform_smul, bilin_smul_second]
  ring

/-- **Scaled reduction step inequality.**  If
`k^2 * qform G y ≤ 2 * k * bilin G x y`, then `qform G (x - k y) ≤ qform G x`. -/
theorem reduction_step_mul_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : ∀ i j, G i j = G j i) (x y : Fin n → ℤ) (k : ℤ)
    (h : k ^ 2 * qform G y ≤ 2 * k * bilin G x y) :
    qform G (subScaled x y k) ≤ qform G x := by
  have hsub := qform_subScaled hG x y k
  linarith

/-- The explicit `D₄` Gram matrix is symmetric. -/
lemma gramD4_symmetric :
    ∀ i j, BerggrenZeta.SymplecticHermiteLadder.gramD4 i j =
      BerggrenZeta.SymplecticHermiteLadder.gramD4 j i := by decide

/-- The abstract reduction step specialised to the `D₄` Gram matrix. -/
theorem gramD4_reduction_step (x y : Fin 4 → ℤ)
    (h : qform BerggrenZeta.SymplecticHermiteLadder.gramD4 y ≤
      2 * bilin BerggrenZeta.SymplecticHermiteLadder.gramD4 x y) :
    qform BerggrenZeta.SymplecticHermiteLadder.gramD4 (x - y) ≤
      qform BerggrenZeta.SymplecticHermiteLadder.gramD4 x :=
  reduction_step_le gramD4_symmetric x y h

/-! ## Integral Gram matrices of the level-15 forms -/

/-- Integral Gram matrix of `4 * Q15_0`. -/
def gram4Q0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 0, 0, 2;
     0, 4, -2, 0;
     0, -2, 16, 0;
     2, 0, 0, 16]

/-- Integral Gram matrix of `8 * Q15_1`. -/
def gram8Q1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![16, -4, 0, 0;
     -4, 16, 0, 0;
     0, 0, 16, 4;
     0, 0, 4, 16]

lemma gram4Q0_symmetric : ∀ i j, gram4Q0 i j = gram4Q0 j i := by decide

lemma gram8Q1_symmetric : ∀ i j, gram8Q1 i j = gram8Q1 j i := by decide

/-- The Gram form of `gram4Q0` is `4 * Q15_0`. -/
lemma qform_gram4Q0 (x : Fin 4 → ℤ) :
    qform gram4Q0 x =
      4 * BerggrenZeta.QuaternionX015.Q0 (x 0) (x 1) (x 2) (x 3) := by
  simp [qform, bilin, gram4Q0, BerggrenZeta.QuaternionX015.Q0, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  ring

/-- The Gram form of `gram8Q1` is `8 * Q15_1`. -/
lemma qform_gram8Q1 (x : Fin 4 → ℤ) :
    qform gram8Q1 x =
      8 * BerggrenZeta.QuaternionX015.Q1 (x 0) (x 1) (x 2) (x 3) := by
  simp [qform, bilin, gram8Q1, BerggrenZeta.QuaternionX015.Q1, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  ring

lemma qform_gram4Q0_nonneg (x : Fin 4 → ℤ) : 0 ≤ qform gram4Q0 x := by
  rw [qform_gram4Q0]
  have := BerggrenZeta.QuaternionX015.Q0_nonneg (x 0) (x 1) (x 2) (x 3)
  nlinarith

lemma qform_gram8Q1_nonneg (x : Fin 4 → ℤ) : 0 ≤ qform gram8Q1 x := by
  rw [qform_gram8Q1]
  have := BerggrenZeta.QuaternionX015.Q1_nonneg (x 0) (x 1) (x 2) (x 3)
  nlinarith

/-- Reduction step for the integral Gram form `4 * Q15_0`. -/
theorem gram4Q0_reduction_step (x y : Fin 4 → ℤ)
    (h : qform gram4Q0 y ≤ 2 * bilin gram4Q0 x y) :
    qform gram4Q0 (x - y) ≤ qform gram4Q0 x :=
  reduction_step_le gram4Q0_symmetric x y h

/-- Reduction step for the integral Gram form `8 * Q15_1`. -/
theorem gram8Q1_reduction_step (x y : Fin 4 → ℤ)
    (h : qform gram8Q1 y ≤ 2 * bilin gram8Q1 x y) :
    qform gram8Q1 (x - y) ≤ qform gram8Q1 x :=
  reduction_step_le gram8Q1_symmetric x y h

/-! ## Explicit coordinate bounds for `Q15_0` and `Q15_1` -/

/-- Division-free coordinate lower bounds for `Q15_0`. -/
theorem Q15_0_coord_sq_bounds (x1 x2 x3 x4 : ℤ) :
    15 * x1 ^ 2 ≤ 16 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ∧
    15 * x2 ^ 2 ≤ 16 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ∧
    15 * x3 ^ 2 ≤ 4 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ∧
    15 * x4 ^ 2 ≤ 4 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 := by
  have h1 : 16 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 - 15 * x1 ^ 2 =
      (x1 + 8 * x4) ^ 2 + (4 * x2 - 2 * x3) ^ 2 + 60 * x3 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q0; ring
  have h2 : 16 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 - 15 * x2 ^ 2 =
      (x2 - 8 * x3) ^ 2 + (4 * x1 + 2 * x4) ^ 2 + 60 * x4 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q0; ring
  have h3 : 4 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 - 15 * x3 ^ 2 =
      (2 * x1 + x4) ^ 2 + (2 * x2 - x3) ^ 2 + 15 * x4 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q0; ring
  have h4 : 4 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 - 15 * x4 ^ 2 =
      (2 * x1 + x4) ^ 2 + (2 * x2 - x3) ^ 2 + 15 * x3 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q0; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x1 + 8 * x4 : ℤ), sq_nonneg (x2 - 8 * x3 : ℤ),
      sq_nonneg (2 * x1 + x4 : ℤ), sq_nonneg (2 * x2 - x3 : ℤ),
      sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]

/-- Division-free coordinate lower bounds for `Q15_1`. -/
theorem Q15_1_coord_sq_bounds (x1 x2 x3 x4 : ℤ) :
    15 * x1 ^ 2 ≤ 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ∧
    15 * x2 ^ 2 ≤ 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ∧
    15 * x3 ^ 2 ≤ 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ∧
    15 * x4 ^ 2 ≤ 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 := by
  have h1 : 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 - 15 * x1 ^ 2 =
      (x1 - 4 * x2) ^ 2 + (4 * x3 + x4) ^ 2 + 15 * x4 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q1; ring
  have h2 : 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 - 15 * x2 ^ 2 =
      (4 * x1 - x2) ^ 2 + (4 * x3 + x4) ^ 2 + 15 * x4 ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q1; ring
  have h3 : 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 - 15 * x3 ^ 2 =
      (4 * x1 - x2) ^ 2 + 15 * x2 ^ 2 + (x3 + 4 * x4) ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q1; ring
  have h4 : 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 - 15 * x4 ^ 2 =
      (4 * x1 - x2) ^ 2 + 15 * x2 ^ 2 + (4 * x3 + x4) ^ 2 := by
    unfold BerggrenZeta.QuaternionX015.Q1; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x1 - 4 * x2 : ℤ), sq_nonneg (4 * x1 - x2 : ℤ),
      sq_nonneg (4 * x3 + x4 : ℤ), sq_nonneg (x3 + 4 * x4 : ℤ),
      sq_nonneg (x2 : ℤ), sq_nonneg (x4 : ℤ)]

/-- For `Q15_0 x ≤ N`, all coordinates satisfy explicit scaled square bounds. -/
theorem Q15_0_coord_sq_le_of_le (N x1 x2 x3 x4 : ℤ)
    (h : BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ≤ N) :
    15 * x1 ^ 2 ≤ 16 * N ∧ 15 * x2 ^ 2 ≤ 16 * N ∧
    15 * x3 ^ 2 ≤ 4 * N ∧ 15 * x4 ^ 2 ≤ 4 * N := by
  have hb := Q15_0_coord_sq_bounds x1 x2 x3 x4
  have h16 : 16 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ≤ 16 * N :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have h4 : 4 * BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ≤ 4 * N :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, h16, h4]

/-- For `Q15_1 x ≤ N`, all coordinates satisfy `15 xi² ≤ 8 N`. -/
theorem Q15_1_coord_sq_le_of_le (N x1 x2 x3 x4 : ℤ)
    (h : BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ≤ N) :
    15 * x1 ^ 2 ≤ 8 * N ∧ 15 * x2 ^ 2 ≤ 8 * N ∧
    15 * x3 ^ 2 ≤ 8 * N ∧ 15 * x4 ^ 2 ≤ 8 * N := by
  have hb := Q15_1_coord_sq_bounds x1 x2 x3 x4
  have h8 : 8 * BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ≤ 8 * N :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, h8]

lemma abs_le_two_of_fifteen_mul_sq_le_sixtyfour (x : ℤ) (h : 15 * x ^ 2 ≤ 64) :
    |x| ≤ 2 := by
  rw [abs_le]
  constructor
  · by_contra hx
    have hx' : x ≤ -3 := by omega
    nlinarith [sq_nonneg (x + 3 : ℤ)]
  · by_contra hx
    have hx' : 3 ≤ x := by omega
    nlinarith [sq_nonneg (x - 3 : ℤ)]

lemma abs_le_one_of_fifteen_mul_sq_le_thirtytwo (x : ℤ) (h : 15 * x ^ 2 ≤ 32) :
    |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra hx
    have hx' : x ≤ -2 := by omega
    nlinarith [sq_nonneg (x + 2 : ℤ)]
  · by_contra hx
    have hx' : 2 ≤ x := by omega
    nlinarith [sq_nonneg (x - 2 : ℤ)]

lemma abs_le_one_of_fifteen_mul_sq_le_sixteen (x : ℤ) (h : 15 * x ^ 2 ≤ 16) :
    |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra hx
    have hx' : x ≤ -2 := by omega
    nlinarith [sq_nonneg (x + 2 : ℤ)]
  · by_contra hx
    have hx' : 2 ≤ x := by omega
    nlinarith [sq_nonneg (x - 2 : ℤ)]

/-- If `Q15_0 x ≤ 4`, then `|x1|,|x2| ≤ 2` and `|x3|,|x4| ≤ 1`. -/
theorem Q15_0_coord_abs_le_of_le_four {x1 x2 x3 x4 : ℤ}
    (h : BerggrenZeta.QuaternionX015.Q0 x1 x2 x3 x4 ≤ 4) :
    |x1| ≤ 2 ∧ |x2| ≤ 2 ∧ |x3| ≤ 1 ∧ |x4| ≤ 1 := by
  have hb := Q15_0_coord_sq_le_of_le 4 x1 x2 x3 x4 h
  exact ⟨abs_le_two_of_fifteen_mul_sq_le_sixtyfour x1 hb.1,
    abs_le_two_of_fifteen_mul_sq_le_sixtyfour x2 hb.2.1,
    abs_le_one_of_fifteen_mul_sq_le_sixteen x3 hb.2.2.1,
    abs_le_one_of_fifteen_mul_sq_le_sixteen x4 hb.2.2.2⟩

/-- If `Q15_1 x ≤ 4`, then all four coordinates satisfy `|xi| ≤ 1`. -/
theorem Q15_1_coord_abs_le_of_le_four {x1 x2 x3 x4 : ℤ}
    (h : BerggrenZeta.QuaternionX015.Q1 x1 x2 x3 x4 ≤ 4) :
    |x1| ≤ 1 ∧ |x2| ≤ 1 ∧ |x3| ≤ 1 ∧ |x4| ≤ 1 := by
  have hb := Q15_1_coord_sq_le_of_le 4 x1 x2 x3 x4 h
  exact ⟨abs_le_one_of_fifteen_mul_sq_le_thirtytwo x1 hb.1,
    abs_le_one_of_fifteen_mul_sq_le_thirtytwo x2 hb.2.1,
    abs_le_one_of_fifteen_mul_sq_le_thirtytwo x3 hb.2.2.1,
    abs_le_one_of_fifteen_mul_sq_le_thirtytwo x4 hb.2.2.2⟩

end BerggrenZeta.QuaternionNormBounds
