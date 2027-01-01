import Mathlib

/-!
# Non-abelian trace cancellation from absence of invariant vectors

This module formalizes the finite-group representation-theoretic statement from
Round 32 Track 2 of the newmath directive, extending the finite abelian
character orthogonality of `Prove2meBridge/FiniteAbelianPoleCancellation.lean`
to arbitrary finite groups (no commutativity assumption).

## Main results

For an arbitrary finite group `G` (`[Group G] [Fintype G]`) and a
finite-dimensional complex matrix representation

```
ρ : G →* Matrix (Fin n) (Fin n) ℂ
```

define the invariant-vector-free property

```
HasNoInvariantVector ρ := ∀ v : Fin n → ℂ, (∀ g : G, ρ g *ᵥ v = v) → v = 0
```

and the group average `P = ∑ g : G, ρ g`.

1. `group_average_mulVec_eq_zero`: if `ρ` has no nonzero invariant vector then
   `P *ᵥ v = 0` for every `v`.
   Proof: `P *ᵥ v` is itself `G`-invariant, because
   `ρ h * P *ᵥ v = (ρ h * P) *ᵥ v = P *ᵥ v`, where `ρ h * P = ∑ g, ρ (h * g) = P`
   by the left-multiplication reindexing `Equiv.mulLeft h`.
2. `group_average_eq_zero`: `P = 0` as a matrix, by testing `P` on the standard
   basis vectors `Pi.single j 1` and using `Matrix.mulVec_single_one`.
3. `trace_sum_eq_zero` and `trace_mul_residue_zero`: `∑ g, trace (ρ g) = 0` and
   `(∑ g, trace (ρ g)) * R = 0` for every `R : ℂ` (the trace of `P = 0`).
4. Explicit non-abelian instantiation for `S₃ = Equiv.Perm (Fin 3)`: the
   standard two-dimensional irreducible representation on the sum-zero subspace
   of `ℂ³`, with basis `(e₀ - e₂, e₁ - e₂)`:
   * `rhoS3`: the monoid hom `Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ`;
   * `rhoS3_invariant_free : HasNoInvariantVector rhoS3`;
   * `s3_group_average_eq_zero : (∑ g : Equiv.Perm (Fin 3), rhoS3 g) = 0`;
   * `s3_trace_sum_zero : (∑ g : Equiv.Perm (Fin 3), Matrix.trace (rhoS3 g)) = 0`;
   * `s3_trace_mul_residue_zero (R : ℂ) :
       (∑ g : Equiv.Perm (Fin 3), Matrix.trace (rhoS3 g)) * R = 0`.

## Honest scope

This is finite-dimensional linear algebra over `ℂ` only.  It does not formalize
the analytic pole-residue interpretation of the common factor `R`; that factor
is an abstract parameter, as in `FiniteAbelianPoleCancellation` and
`GenericPoleCancellation`.  The matrix representation is a monoid hom into the
full matrix monoid; since `G` is a group every `ρ g` is invertible, but the
invertibility is not needed in the argument.
-/

namespace NonAbelianTraceCancellation

open scoped BigOperators
open Matrix

/-! ## General finite non-abelian group average -/

/-- A matrix representation `ρ : G →* Matrix (Fin n) (Fin n) ℂ` has no nonzero
`G`-invariant vector. -/
def HasNoInvariantVector {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ v : Fin n → ℂ, (∀ g : G, ρ g *ᵥ v = v) → v = 0

/-- If `ρ` has no nonzero invariant vector, then the group average annihilates
every vector: `(∑ g, ρ g) *ᵥ v = 0`. -/
theorem group_average_mulVec_eq_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : HasNoInvariantVector ρ)
    (v : Fin n → ℂ) :
    (∑ g : G, ρ g) *ᵥ v = 0 := by
  have hfix : ∀ h : G,
      ρ h *ᵥ ((∑ g : G, ρ g) *ᵥ v) = ((∑ g : G, ρ g) *ᵥ v) := by
    intro h
    have hsum : ρ h * (∑ g : G, ρ g) = ∑ g : G, ρ g := by
      rw [Finset.mul_sum]
      simp_rw [← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun x : G => ρ x)
    rw [Matrix.mulVec_mulVec, hsum]
  exact hρ _ hfix

/-- If `ρ` has no nonzero invariant vector, the group average matrix vanishes:
`∑ g : G, ρ g = 0`. -/
theorem group_average_eq_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : HasNoInvariantVector ρ) :
    (∑ g : G, ρ g) = 0 := by
  ext i j
  have h := group_average_mulVec_eq_zero (n := n) ρ hρ (Pi.single j 1)
  have hi := congrFun h i
  rw [Matrix.mulVec_single_one] at hi
  simpa [Matrix.col] using hi

/-- The trace of the group average vanishes:
`∑ g : G, trace (ρ g) = 0`. -/
theorem trace_sum_eq_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : HasNoInvariantVector ρ) :
    (∑ g : G, Matrix.trace (ρ g)) = 0 := by
  have h := group_average_eq_zero (n := n) ρ hρ
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_sum, Matrix.trace_zero] at htr
  exact htr

/-- Multiplying the trace sum by any common residue `R : ℂ` gives zero. -/
theorem trace_mul_residue_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : HasNoInvariantVector ρ)
    (R : ℂ) :
    (∑ g : G, Matrix.trace (ρ g)) * R = 0 := by
  rw [trace_sum_eq_zero (n := n) ρ hρ, zero_mul]

/-! ## The standard two-dimensional irreducible representation of `S₃` -/

/-- Coordinates of `(x₀,x₁,x₂)` (with `x₀+x₁+x₂=0`) in the basis
`(e₀ - e₂, e₁ - e₂)`, i.e. the coefficients of `x₀`, `x₁`, `x₂`. -/
def s3Coeff (k : Fin 3) : Fin 2 → ℤ :=
  if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else ![-1, -1]

/-- The integral matrix of the permutation action on the sum-zero subspace of
`ℂ³` in the basis `(e₀ - e₂, e₁ - e₂)`. -/
def s3MatZ (p : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => s3Coeff (p.symm i.castSucc) j

lemma s3MatZ_one : s3MatZ 1 = 1 := by decide

lemma s3MatZ_mul : ∀ p q : Equiv.Perm (Fin 3),
    s3MatZ (p * q) = s3MatZ p * s3MatZ q := by decide

/-- The complex matrix representation of `S₃` obtained by casting `s3MatZ`. -/
noncomputable def s3MatC (p : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s3MatZ p).map (Int.castRingHom ℂ)

lemma s3MatC_one : s3MatC 1 = 1 := by
  simp [s3MatC, s3MatZ_one, Matrix.map_one]

lemma s3MatC_mul (p q : Equiv.Perm (Fin 3)) :
    s3MatC (p * q) = s3MatC p * s3MatC q := by
  simp only [s3MatC, s3MatZ_mul]
  exact Matrix.map_mul

/-- The two-dimensional irreducible complex representation of
`S₃ = Equiv.Perm (Fin 3)` on the sum-zero subspace of `ℂ³`. -/
noncomputable def rhoS3 : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := s3MatC
  map_one' := s3MatC_one
  map_mul' := fun p q => s3MatC_mul p q

lemma rhoS3_swap01 : rhoS3 (Equiv.swap 0 1) = !![0, 1; 1, 0] := by
  have hZ : s3MatZ (Equiv.swap 0 1) = !![0, 1; 1, 0] := by decide
  change s3MatC (Equiv.swap 0 1) = !![0, 1; 1, 0]
  simp only [s3MatC, hZ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

lemma rhoS3_swap02 : rhoS3 (Equiv.swap 0 2) = !![-1, -1; 0, 1] := by
  have hZ : s3MatZ (Equiv.swap 0 2) = !![-1, -1; 0, 1] := by decide
  change s3MatC (Equiv.swap 0 2) = !![-1, -1; 0, 1]
  simp only [s3MatC, hZ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `S₃` is non-abelian: the transpositions `(0 1)` and `(0 2)` do not commute. -/
theorem s3_noncommutative :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2 ≠
      Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  intro h
  have h0 := congrArg (fun e : Equiv.Perm (Fin 3) => e (0 : Fin 3)) h
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0

/-- The standard two-dimensional representation of `S₃` has no nonzero
invariant vector. -/
theorem rhoS3_invariant_free : HasNoInvariantVector rhoS3 := by
  intro v hv
  have h01 := congrFun (hv (Equiv.swap 0 1)) 0
  have h02 := congrFun (hv (Equiv.swap 0 2)) 0
  simp [rhoS3_swap01, rhoS3_swap02, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h01 h02
  have h0 : v 0 = 0 := by
    have h3 : (3 : ℂ) * v 0 = 0 := by
      have htmp := h02
      rw [h01] at htmp
      linear_combination -htmp
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have h1 : v 1 = 0 := by
    rw [h01]
    exact h0
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The group average of the standard `S₃` representation is the zero matrix. -/
theorem s3_group_average_eq_zero :
    (∑ g : Equiv.Perm (Fin 3), rhoS3 g) = 0 :=
  group_average_eq_zero rhoS3 rhoS3_invariant_free

/-- The trace sum of the standard `S₃` representation vanishes. -/
theorem s3_trace_sum_zero :
    (∑ g : Equiv.Perm (Fin 3), Matrix.trace (rhoS3 g)) = 0 :=
  trace_sum_eq_zero rhoS3 rhoS3_invariant_free

/-- The trace sum times any common residue vanishes for `S₃`. -/
theorem s3_trace_mul_residue_zero (R : ℂ) :
    (∑ g : Equiv.Perm (Fin 3), Matrix.trace (rhoS3 g)) * R = 0 :=
  trace_mul_residue_zero rhoS3 rhoS3_invariant_free R

end NonAbelianTraceCancellation
