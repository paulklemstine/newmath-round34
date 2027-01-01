import Mathlib

/-!
# Siegel Gram matrix: PSD, unimodular invariance, and even diagonals

For vectors `v1 v2 : Fin d → ℝ`, this module defines the `2 × 2` Gram matrix

```
T(v1, v2) = [[v1·v1, v1·v2],
              [v2·v1, v2·v2]]
```

with entries `gram11`, `gram12`, `gram21`, `gram22`, and proves:

1. **Cauchy–Schwarz / positive semidefiniteness.**
   * `cauchy_schwarz_sq : (dotR v w)^2 ≤ normSqR v * normSqR w`.
   * `gram11_mul_gram22_sub_gram12_sq_nonneg :
     0 ≤ gram11 v1 v2 * gram22 v1 v2 - gram12 v1 v2 ^ 2`.
   * `det_gramMatrix_eq` and `det_gramMatrix_nonneg`:
     `(gramMatrix v1 v2).det = normSqR v1 * normSqR v2 - (dotR v1 v2)^2 ≥ 0`.
   * `gramMatrix_posSemidef : (gramMatrix v1 v2).PosSemidef`, with
     `dotProduct_gramMatrix_mulVec : star x ⬝ᵥ (gramMatrix v1 v2 *ᵥ x)
     = ∑ i, (x 0 * v1 i + x 1 * v2 i)^2`.

2. **Unimodular `GL₂(ℤ)` invariance.**
   * `liftInt2 : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℝ` is the
     entrywise real lift, with `det_liftInt2 : (liftInt2 U).det = (U.det : ℝ)`.
   * `det_conj_transpose_mul`:
     `det ((liftInt2 U)ᵀ * T * liftInt2 U) = T.det * (U.det : ℝ)^2` for every
     `2 × 2` real `T` and every integer `U` (via `Matrix.det_mul` and
     `Matrix.det_transpose`).
   * `det_conj_transpose_mul_eq_of_det_pm_one`:
     if `U.det = 1 ∨ U.det = -1`, then
     `det ((liftInt2 U)ᵀ * T * liftInt2 U) = T.det`.

3. **Even-lattice Gram matrices have even diagonal entries.**
   * `even_sq_sub_self : Even (a^2 - a)` for every `a : ℤ`.
   * `dotInt_self_parity : Even (dotInt v v) ↔ Even (∑ i, v i)`.
   * `evenLattice_gramInt_diag_even`: for a `Submodule ℤ (Fin d → ℤ)` satisfying
     `IsEvenLattice L := ∀ v ∈ L, Even (dotInt v v)`, both diagonal entries of
     the integer Gram matrix `gramInt v1 v2` are even for `v1, v2 ∈ L`.
   * `even_qform_gram_diag_even`: if an integral quadratic form
     `qformInt G v = v ⬝ᵥ (G *ᵥ v)` is even for every `v : Fin n → ℤ`, then
     every diagonal entry `G i i` is even.
   * `evenLattice_realGram_diagonal_even`: for an even lattice of integer
     vectors, the real Gram matrix of the embedded vectors has diagonals
     `2 m` for integers `m`.

## Honest scope

Everything here is finite-dimensional linear algebra over `ℝ` and `ℤ` with
explicit statements.  The even-lattice predicate is imposed as the defining
condition `∀ v ∈ L, Even (dotInt v v)` (or `∀ v, Even (qformInt G v)` for the
Gram-form version); no classification of even lattices or root-system theory
is formalized.
-/

namespace SiegelGramInvariance

open scoped BigOperators
open Matrix

/-! ## Real inner product and Cauchy–Schwarz -/

/-- Standard real dot product on `ℝ^d`. -/
def dotR {d : ℕ} (v w : Fin d → ℝ) : ℝ := ∑ i, v i * w i

/-- Standard real squared norm on `ℝ^d`. -/
def normSqR {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i, v i ^ 2

lemma dotR_comm {d : ℕ} (v w : Fin d → ℝ) : dotR v w = dotR w v := by
  simp only [dotR]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dotR_self_eq_normSqR {d : ℕ} (v : Fin d → ℝ) : dotR v v = normSqR v := by
  simp only [dotR, normSqR, sq]

/-- **Cauchy–Schwarz inequality**, squared form, for real vectors. -/
theorem cauchy_schwarz_sq {d : ℕ} (v w : Fin d → ℝ) :
    (dotR v w) ^ 2 ≤ normSqR v * normSqR w := by
  simpa [dotR, normSqR] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) v w)

/-! ## The `2 × 2` Gram matrix -/

/-- Explicit first diagonal entry `v1·v1`. -/
def gram11 {d : ℕ} (v1 _v2 : Fin d → ℝ) : ℝ := dotR v1 v1

/-- Explicit off-diagonal entry `v1·v2`. -/
def gram12 {d : ℕ} (v1 v2 : Fin d → ℝ) : ℝ := dotR v1 v2

/-- Explicit second off-diagonal entry `v2·v1`. -/
def gram21 {d : ℕ} (v1 v2 : Fin d → ℝ) : ℝ := dotR v2 v1

/-- Explicit second diagonal entry `v2·v2`. -/
def gram22 {d : ℕ} (_v1 v2 : Fin d → ℝ) : ℝ := dotR v2 v2

/-- The Gram matrix
`T(v1,v2) = [[v1·v1, v1·v2], [v2·v1, v2·v2]]`. -/
def gramMatrix {d : ℕ} (v1 v2 : Fin d → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![dotR v1 v1, dotR v1 v2; dotR v2 v1, dotR v2 v2]

lemma gramMatrix_apply_zero_zero {d : ℕ} (v1 v2 : Fin d → ℝ) :
    gramMatrix v1 v2 0 0 = gram11 v1 v2 := rfl

lemma gramMatrix_apply_zero_one {d : ℕ} (v1 v2 : Fin d → ℝ) :
    gramMatrix v1 v2 0 1 = gram12 v1 v2 := rfl

lemma gramMatrix_apply_one_zero {d : ℕ} (v1 v2 : Fin d → ℝ) :
    gramMatrix v1 v2 1 0 = gram21 v1 v2 := rfl

lemma gramMatrix_apply_one_one {d : ℕ} (v1 v2 : Fin d → ℝ) :
    gramMatrix v1 v2 1 1 = gram22 v1 v2 := rfl

lemma gramMatrix_symm {d : ℕ} (v1 v2 : Fin d → ℝ) :
    (gramMatrix v1 v2)ᵀ = gramMatrix v1 v2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, dotR_comm]

/-- The determinant is `g11 * g22 - g12²`. -/
theorem det_gramMatrix_eq {d : ℕ} (v1 v2 : Fin d → ℝ) :
    (gramMatrix v1 v2).det = normSqR v1 * normSqR v2 - (dotR v1 v2) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [gramMatrix, dotR_comm, dotR_self_eq_normSqR]
  ring

/-- **PSD determinant inequality**: `0 ≤ g11 * g22 - g12²`. -/
theorem gram11_mul_gram22_sub_gram12_sq_nonneg {d : ℕ} (v1 v2 : Fin d → ℝ) :
    0 ≤ gram11 v1 v2 * gram22 v1 v2 - gram12 v1 v2 ^ 2 := by
  have h := cauchy_schwarz_sq v1 v2
  simp only [gram11, gram22, gram12, dotR_self_eq_normSqR]
  linarith

/-- The Gram matrix has nonnegative determinant. -/
theorem det_gramMatrix_nonneg {d : ℕ} (v1 v2 : Fin d → ℝ) :
    0 ≤ (gramMatrix v1 v2).det := by
  rw [det_gramMatrix_eq]
  have h := cauchy_schwarz_sq v1 v2
  linarith

lemma gramMatrix_isHermitian {d : ℕ} (v1 v2 : Fin d → ℝ) :
    (gramMatrix v1 v2).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gramMatrix, dotR_comm]

/-- The quadratic form of the Gram matrix is the squared norm of
`x₀ v1 + x₁ v2`. -/
lemma dotProduct_gramMatrix_mulVec {d : ℕ} (v1 v2 : Fin d → ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (gramMatrix v1 v2 *ᵥ x) = ∑ i, (x 0 * v1 i + x 1 * v2 i) ^ 2 := by
  have hL : star x ⬝ᵥ (gramMatrix v1 v2 *ᵥ x) =
      (x 0 * x 0) * (dotR v1 v1) + (x 0 * x 1) * (dotR v1 v2) +
        (x 1 * x 0) * (dotR v2 v1) + (x 1 * x 1) * (dotR v2 v2) := by
    simp [gramMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hterm : ∀ i, (x 0 * v1 i + x 1 * v2 i) ^ 2 =
      (x 0 * x 0) * (v1 i * v1 i) + (x 0 * x 1) * (v1 i * v2 i) +
        (x 1 * x 0) * (v2 i * v1 i) + (x 1 * x 1) * (v2 i * v2 i) := by
    intro i
    ring
  rw [hL]
  simp only [dotR]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Positive semidefiniteness** of the Gram matrix. -/
theorem gramMatrix_posSemidef {d : ℕ} (v1 v2 : Fin d → ℝ) :
    (gramMatrix v1 v2).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gramMatrix_isHermitian v1 v2)
  intro x
  rw [dotProduct_gramMatrix_mulVec]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-! ## Unimodular `GL₂(ℤ)` invariance of the determinant -/

/-- Entrywise real lift of an integer `2 × 2` matrix. -/
def liftInt2 (U : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  U.map (Int.castRingHom ℝ)

lemma det_liftInt2 (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (liftInt2 U).det = (U.det : ℝ) := by
  simpa [liftInt2] using (Int.cast_det (R := ℝ) U).symm

/-- **Determinant conjugation identity**:
`det(Uᵀ T U) = det T * (det U)²`. -/
theorem det_conj_transpose_mul (T : Matrix (Fin 2) (Fin 2) ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) :
    ((liftInt2 U)ᵀ * T * liftInt2 U).det = T.det * ((U.det : ℝ) ^ 2) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_liftInt2]
  ring

/-- **Unimodular invariance**: for `U ∈ GL₂(ℤ)` (`det U = ±1`),
`det(Uᵀ T U) = det T`. -/
theorem det_conj_transpose_mul_eq_of_det_pm_one (T : Matrix (Fin 2) (Fin 2) ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1 ∨ U.det = -1) :
    ((liftInt2 U)ᵀ * T * liftInt2 U).det = T.det := by
  rw [det_conj_transpose_mul]
  rcases hU with h | h <;> simp [h]

/-! ## Even-lattice Gram diagonals -/

/-- Standard integer dot product on `ℤ^d`. -/
def dotInt {d : ℕ} (v w : Fin d → ℤ) : ℤ := ∑ i, v i * w i

/-- `a² - a` is even for every integer `a`. -/
lemma even_sq_sub_self (a : ℤ) : Even (a ^ 2 - a) := by
  have h : Even (a * (a - 1)) := Int.even_mul_pred_self a
  have heq : a ^ 2 - a = a * (a - 1) := by ring
  rwa [heq]

/-- Parity of an integer squared norm: `∑ v_i² ≡ ∑ v_i (mod 2)`. -/
lemma dotInt_self_parity {d : ℕ} (v : Fin d → ℤ) :
    Even (dotInt v v) ↔ Even (∑ i, v i) := by
  have hdiff : dotInt v v - ∑ i, v i = ∑ i, (v i ^ 2 - v i) := by
    simp [dotInt, Finset.sum_sub_distrib, sq]
  have he : Even (dotInt v v - ∑ i, v i) := by
    rw [hdiff, even_iff_two_dvd]
    exact Finset.dvd_sum (fun i _ => even_iff_two_dvd.mp (even_sq_sub_self (v i)))
  constructor
  · intro h
    have hs : dotInt v v = (dotInt v v - ∑ i, v i) + ∑ i, v i := by ring
    rw [hs] at h
    rcases h with ⟨m, hm⟩
    rcases he with ⟨k, hk⟩
    exact ⟨m - k, by linarith⟩
  · intro h
    have hs : dotInt v v = (dotInt v v - ∑ i, v i) + ∑ i, v i := by ring
    rw [hs]
    rcases he with ⟨k, hk⟩
    rcases h with ⟨m, hm⟩
    exact ⟨k + m, by linarith⟩

/-- Integer Gram matrix of two integer vectors. -/
def gramInt {d : ℕ} (v1 v2 : Fin d → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![dotInt v1 v1, dotInt v1 v2; dotInt v2 v1, dotInt v2 v2]

/-- Predicate: every vector in a `ℤ`-submodule has even squared norm. -/
def IsEvenLattice {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) : Prop :=
  ∀ v ∈ L, Even (dotInt v v)

/-- **Even-lattice Gram diagonals (integer)**: both diagonal entries of
`gramInt v1 v2` are even for `v1, v2` in an even lattice. -/
theorem evenLattice_gramInt_diag_even {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)}
    (hL : IsEvenLattice L) {v1 v2 : Fin d → ℤ} (h1 : v1 ∈ L) (h2 : v2 ∈ L) :
    Even (gramInt v1 v2 0 0) ∧ Even (gramInt v1 v2 1 1) := by
  constructor
  · simpa [gramInt] using hL v1 h1
  · simpa [gramInt] using hL v2 h2

/-- Integer quadratic form of a Gram matrix. -/
def qformInt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  v ⬝ᵥ (G *ᵥ v)

/-- **Even quadratic form forces even diagonal**: if `qformInt G v` is even for
every `v`, then every diagonal entry `G i i` is even (evaluate at the standard
basis vector `eᵢ`). -/
theorem even_qform_gram_diag_even {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : ∀ v : Fin n → ℤ, Even (qformInt G v)) (i : Fin n) : Even (G i i) := by
  have h := hG (fun j => if j = i then 1 else 0)
  have hdiag : qformInt G (fun j => if j = i then 1 else 0) = G i i := by
    simp [qformInt, Matrix.mulVec, dotProduct]
  rwa [hdiag] at h

/-- Embed an integer vector into `ℝ^d`. -/
def toRealVec {d : ℕ} (v : Fin d → ℤ) : Fin d → ℝ := fun i => (v i : ℝ)

lemma dotR_toRealVec {d : ℕ} (v w : Fin d → ℤ) :
    dotR (toRealVec v) (toRealVec w) = (dotInt v w : ℝ) := by
  simp [dotR, dotInt, toRealVec]

lemma gramMatrix_toRealVec_eq_map_gramInt {d : ℕ} (v1 v2 : Fin d → ℤ) :
    gramMatrix (toRealVec v1) (toRealVec v2) =
      (gramInt v1 v2).map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, gramInt, dotR_toRealVec]

/-- **Even-lattice Gram diagonals (real)**: if `v1, v2` lie in an even lattice
of integer vectors, then the two diagonal entries of the real Gram matrix
`gramMatrix (toRealVec v1) (toRealVec v2)` are `2 m` for integers `m`. -/
theorem evenLattice_realGram_diagonal_even {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)}
    (hL : IsEvenLattice L) {v1 v2 : Fin d → ℤ} (h1 : v1 ∈ L) (h2 : v2 ∈ L) :
    (∃ m : ℤ, gramMatrix (toRealVec v1) (toRealVec v2) 0 0 = (2 * (m : ℝ))) ∧
    (∃ m : ℤ, gramMatrix (toRealVec v1) (toRealVec v2) 1 1 = (2 * (m : ℝ))) := by
  have h1e := hL v1 h1
  have h2e := hL v2 h2
  constructor
  · rcases h1e with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hcast : ((dotInt v1 v1 : ℤ) : ℝ) = 2 * (m : ℝ) := by
      rw [hm]
      push_cast
      ring
    simpa [gramMatrix, dotR_toRealVec] using hcast
  · rcases h2e with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hcast : ((dotInt v2 v2 : ℤ) : ℝ) = 2 * (m : ℝ) := by
      rw [hm]
      push_cast
      ring
    simpa [gramMatrix, dotR_toRealVec] using hcast

end SiegelGramInvariance
