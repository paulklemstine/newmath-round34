import Mathlib

/-!
# The affine semidirect product `Mat₂(R) ⋉ R²` and coboundary invariance

For a commutative ring `R`, the affine semidirect product is the type
`Aff R = Mat₂(R) × R²` with the law of affine maps `v ↦ M v + t`:

```
(M₁, t₁) * (M₂, t₂) = (M₁ M₂, t₁ + M₁ t₂).
```

On the subset `det M = 1` (i.e. `SL₂(R) ⋉ R²`, in particular `SL₂(ℤ) ⋉ ℤ²`
and `SL₂(ZMod p) ⋉ (ZMod p)²`) the inverse is
`(M, t)⁻¹ = (adjugate M, -adjugate M *ᵥ t)`; for every element with
`M.det = 1` this is a two-sided inverse because
`M * adjugate M = det M • 1 = 1` and `adjugate M * M = 1`.

This module proves:

1. **Group axioms** for the semidirect product law: `mul_assoc`, `one_mul`,
   `mul_one`, and under `M.det = 1`, `mul_inv` and `inv_mul`.
2. **Conjugation by a translation `(I, v₀)`**:
   * left conjugation:
     `(I, v₀) * (M, t) * (I, v₀)⁻¹ = (M, t + (I - M) v₀)`
     (`conj_left_translation`);
   * right conjugation:
     `(I, v₀)⁻¹ * (M, t) * (I, v₀) = (M, t + (M - I) v₀)`
     (`conj_right_translation`).

   The two signs differ because the action is left-acting.  The formula
   `(M, t) ↦ (M, t + (M - I) v₀)` quoted in the directive is the
   right-conjugation formula `(I, v₀)⁻¹ * (M, t) * (I, v₀)`.
3. **Coboundary invariance.**  With `coboundary M v₀ = (M - I) *ᵥ v₀`:
   * `coboundary_mul`: `(M, (M-I)v₀) * (N, (N-I)v₀) =
     (MN, (MN-I)v₀)`, so every word `w` in generators gets
     `t_w = (M_w - I) v₀`;
   * `coboundary_fixed_point`: `(M, (M-I)v₀)` fixes `-v₀`;
   * `coboundary_eq_conj_right`: `(M, (M-I)v₀)` is conjugate by the single
     translation `(I, v₀)` to the linear element `(M, 0)`.

## Relation to the Round-33 Track-3 null control

The Round-33 affine `SL₂(ℤ) ⋉ ℤ²` transfer operator on `W_no_run` used the
coboundary null control `t_g = (M_g - I) v₀` with `v₀ = (1, 2)`.  Every branch
`(M_w, t_w)` is conjugate by the same translation `(I, v₀)` to `(M_w, 0)`, so
the gauge-covariant twisted operator is similar to the untwisted one and the
affine spectral gap is identically `Δ = 0` for every modulus `p`.  The common
fixed point of the lifted generators is `-v₀ = (p-1, p-2) mod p`, matching the
Round-33 explicit values `(4,3), (6,5), (10,9), (12,11)` at
`p = 5, 7, 11, 13`.  The literal fixed-`ξ` scalar twist is not a coboundary of
this form and fails the null control (Round-33 erratum).

Concrete Berggren data formalized below:
`MA = [[2,-1],[1,0]]`, `MC = [[1,2],[0,1]]` (both in `SL₂(ℤ)`), the null
translations at `v₀ = (1,2)` are `(-1,-1)` and `(4,0)`, the block words
`AC`, `AC²` have null translations `(7,3)`, `(15,7)`, and
`MB = [[2,1],[1,0]]` has determinant `-1` (hence is not in `SL₂(ℤ)`, as noted
in `ERRATA.md`).
-/

namespace AffineCoboundaryInvariance

open scoped Matrix BigOperators

/-! ## The semidirect product law -/

/-- The affine semidirect product `Mat₂(R) ⋉ R²`, represented as pairs
`(M, t)` acting by `v ↦ M v + t`. -/
abbrev Aff (R : Type*) [CommRing R] := Matrix (Fin 2) (Fin 2) R × (Fin 2 → R)

/-- Semidirect product law `(M₁,t₁) * (M₂,t₂) = (M₁ M₂, t₁ + M₁ t₂)`. -/
def mul {R : Type*} [CommRing R] (g h : Aff R) : Aff R :=
  (g.1 * h.1, g.2 + g.1 *ᵥ h.2)

/-- The identity element `(I, 0)`. -/
def one {R : Type*} [CommRing R] : Aff R := (1, 0)

/-- The inverse candidate `(M, t)⁻¹ = (adjugate M, -adjugate M *ᵥ t)`.  It is a
two-sided inverse whenever `M.det = 1`. -/
noncomputable def inv {R : Type*} [CommRing R] (g : Aff R) : Aff R :=
  (g.1.adjugate, -(g.1.adjugate *ᵥ g.2))

/-- The pure translation `(I, v)`. -/
def translation {R : Type*} [CommRing R] (v : Fin 2 → R) : Aff R := (1, v)

/-- The coboundary translation `(M - I) v₀`. -/
def coboundary {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) : Fin 2 → R :=
  (M - 1) *ᵥ v0

/-! ## Semigroup and group axioms -/

theorem mul_assoc {R : Type*} [CommRing R] (g h k : Aff R) :
    mul (mul g h) k = mul g (mul h k) := by
  apply Prod.ext
  · show (g.1 * h.1) * k.1 = g.1 * (h.1 * k.1)
    exact Matrix.mul_assoc g.1 h.1 k.1
  · funext i
    have hmv : ((g.1 * h.1) *ᵥ k.2) = g.1 *ᵥ (h.1 *ᵥ k.2) :=
      (Matrix.mulVec_mulVec k.2 g.1 h.1).symm
    simp only [mul, Pi.add_apply]
    rw [hmv, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    abel

theorem one_mul {R : Type*} [CommRing R] (g : Aff R) :
    mul one g = g := by
  apply Prod.ext
  · simp [mul, one]
  · funext i
    simp [mul, one]

theorem mul_one {R : Type*} [CommRing R] (g : Aff R) :
    mul g one = g := by
  apply Prod.ext
  · simp [mul, one]
  · funext i
    simp [mul, one]

/-- For `M.det = 1`, `(M, t) * inv (M, t) = (I, 0)`. -/
theorem mul_inv {R : Type*} [CommRing R] (g : Aff R) (hg : g.1.det = 1) :
    mul g (inv g) = one := by
  apply Prod.ext
  · simp only [mul, inv, one]
    rw [Matrix.mul_adjugate, hg]
    simp
  · funext i
    have h1 : g.1 * g.1.adjugate = 1 := by
      rw [Matrix.mul_adjugate, hg]
      simp
    simp only [mul, inv, one, Pi.add_apply, Pi.zero_apply, Matrix.mulVec_neg]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    simp

/-- For `M.det = 1`, `inv (M, t) * (M, t) = (I, 0)`. -/
theorem inv_mul {R : Type*} [CommRing R] (g : Aff R) (hg : g.1.det = 1) :
    mul (inv g) g = one := by
  apply Prod.ext
  · simp only [mul, inv, one]
    rw [Matrix.adjugate_mul, hg]
    simp
  · funext i
    simp only [mul, inv, one, Pi.add_apply, Pi.zero_apply, Pi.neg_apply]
    abel

theorem det_mul {R : Type*} [CommRing R] (g h : Aff R) :
    (mul g h).1.det = g.1.det * h.1.det := by
  simp [mul, Matrix.det_mul]

theorem det_inv {R : Type*} [CommRing R] (g : Aff R) (hg : g.1.det = 1) :
    (inv g).1.det = 1 := by
  simp only [inv]
  rw [Matrix.det_adjugate, hg]
  norm_num

/-! ## Translations and conjugation -/

theorem inv_translation {R : Type*} [CommRing R] (v : Fin 2 → R) :
    inv (translation v) = translation (-v) := by
  apply Prod.ext
  · simp [inv, translation]
  · funext i
    simp [inv, translation]

/-- Right multiplication by a translation: `(M,t) * (I,v) = (M, t + M v)`. -/
theorem mul_translation {R : Type*} [CommRing R] (g : Aff R) (v : Fin 2 → R) :
    mul g (translation v) = (g.1, g.2 + g.1 *ᵥ v) := by
  apply Prod.ext
  · simp [mul, translation]
  · rfl

/-- Left multiplication by a translation: `(I,v) * (M,t) = (M, v + t)`. -/
theorem translation_mul {R : Type*} [CommRing R] (v : Fin 2 → R) (g : Aff R) :
    mul (translation v) g = (g.1, v + g.2) := by
  apply Prod.ext
  · simp [mul, translation]
  · funext i
    simp [mul, translation]

/-- Left conjugation by `(I, v₀)`:
`(I,v₀) * (M,t) * (I,v₀)⁻¹ = (M, t + (I - M) v₀)`. -/
theorem conj_left_translation {R : Type*} [CommRing R] (g : Aff R) (v0 : Fin 2 → R) :
    mul (mul (translation v0) g) (inv (translation v0)) =
      (g.1, g.2 + ((1 : Matrix (Fin 2) (Fin 2) R) - g.1) *ᵥ v0) := by
  rw [inv_translation]
  have hvec : (v0 + g.2) + g.1 *ᵥ (-v0) =
      g.2 + ((1 : Matrix (Fin 2) (Fin 2) R) - g.1) *ᵥ v0 := by
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    abel
  apply Prod.ext
  · simp [mul, translation]
  · simpa [mul, translation] using hvec

/-- Right conjugation by `(I, v₀)`:
`(I,v₀)⁻¹ * (M,t) * (I,v₀) = (M, t + (M - I) v₀)`. -/
theorem conj_right_translation {R : Type*} [CommRing R] (g : Aff R) (v0 : Fin 2 → R) :
    mul (mul (inv (translation v0)) g) (translation v0) =
      (g.1, g.2 + (g.1 - (1 : Matrix (Fin 2) (Fin 2) R)) *ᵥ v0) := by
  rw [inv_translation]
  have hvec : (-v0 + g.2) + g.1 *ᵥ v0 =
      g.2 + (g.1 - (1 : Matrix (Fin 2) (Fin 2) R)) *ᵥ v0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    abel
  apply Prod.ext
  · simp [mul, translation]
  · simpa [mul, translation] using hvec

/-- The directive's formula `(M,t) ↦ (M, t + (M - I) v₀)` is exactly right
conjugation by `(I, v₀)`. -/
theorem conj_right_eq_coboundary {R : Type*} [CommRing R] (g : Aff R) (v0 : Fin 2 → R) :
    mul (mul (inv (translation v0)) g) (translation v0) =
      (g.1, g.2 + coboundary g.1 v0) :=
  conj_right_translation g v0

/-- Left conjugation gives the opposite sign: `t + (I - M) v₀ =
t - (M - I) v₀`. -/
theorem conj_left_eq_neg_coboundary {R : Type*} [CommRing R] (g : Aff R) (v0 : Fin 2 → R) :
    mul (mul (translation v0) g) (inv (translation v0)) =
      (g.1, g.2 + coboundary g.1 (-v0)) := by
  rw [conj_left_translation]
  congr 1
  funext i
  simp [coboundary, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-! ## Coboundary multiplicativity, fixed point, and conjugacy -/

/-- Coboundary translations multiply:
`((M - I)v₀) ⊕ M((N - I)v₀) = (MN - I)v₀`. -/
theorem coboundary_mul {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    mul ((M, coboundary M v0) : Aff R) ((N, coboundary N v0) : Aff R) =
      (M * N, coboundary (M * N) v0) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [mul, coboundary, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
    abel

/-- The affine element `(M, (M - I)v₀)` fixes `-v₀`. -/
theorem coboundary_fixed_point {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    M *ᵥ (-v0) + coboundary M v0 = -v0 := by
  simp only [coboundary, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  abel

/-- The coboundary element is conjugate to the linear element by the same
translation `(I, v₀)` for every `M`. -/
theorem coboundary_eq_conj_right {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    ((M, coboundary M v0) : Aff R) =
      mul (mul (inv (translation v0)) (M, 0)) (translation v0) := by
  rw [conj_right_translation]
  apply Prod.ext
  · rfl
  · funext i
    simp [coboundary]

theorem coboundary_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    coboundary M 0 = 0 := by
  simp [coboundary]

/-- Conjugating a coboundary element back by `(I,v₀)` gives the linear element. -/
theorem conj_coboundary_eq_linear {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    mul (mul (translation v0) (M, coboundary M v0)) (inv (translation v0)) =
      (M, 0) := by
  rw [conj_left_eq_neg_coboundary]
  apply Prod.ext
  · rfl
  · funext i
    have h1 : coboundary M v0 = M *ᵥ v0 - v0 := by
      simp [coboundary, Matrix.sub_mulVec, Matrix.one_mulVec]
    have h2 : coboundary M (-v0) = -(M *ᵥ v0 - v0) := by
      simp [coboundary, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
    rw [h1, h2]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply]
    abel

/-! ## Relation to the Round-33 null control -/

/-- The Round-33 null-control vector `v₀ = (1, 2)`. -/
def v0Null : Fin 2 → ℤ := ![1, 2]

/-- `M_A = [[2,-1],[1,0]]`. -/
def MA : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; 1, 0]

/-- `M_C = [[1,2],[0,1]]`. -/
def MC : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]

/-- `M_B = [[2,1],[1,0]]`. -/
def MB : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 0]

theorem MA_det : MA.det = 1 := by norm_num [MA, Matrix.det_fin_two]
theorem MC_det : MC.det = 1 := by norm_num [MC, Matrix.det_fin_two]
theorem MB_det : MB.det = -1 := by norm_num [MB, Matrix.det_fin_two]

/-- `M_A` has determinant `1`, hence `(MA, (MA-I)v₀)` is invertible. -/
theorem mul_inv_MA (g : Aff ℤ) (hg : g.1 = MA) :
    mul g (inv g) = one := by
  apply mul_inv
  rw [hg, MA_det]

theorem coboundary_MA_v0Null :
    coboundary MA v0Null = ![-1, -1] := by
  decide

theorem coboundary_MC_v0Null :
    coboundary MC v0Null = ![4, 0] := by
  decide

/-- Null control for the word `A C`: `t_{AC} = (M_{AC} - I)(1,2) = (7,3)`. -/
theorem coboundary_MA_mul_MC_v0Null :
    coboundary (MA * MC) v0Null = ![7, 3] := by
  decide

/-- Null control for the word `A C²`: `t_{AC²} = (M_{AC²} - I)(1,2) = (15,7)`. -/
theorem coboundary_MA_mul_MC_sq_v0Null :
    coboundary (MA * MC ^ 2) v0Null = ![15, 7] := by
  decide

/-- Null-control block multiplicativity: the null translation of `AC` is the
semidirect product of the null translations of `A` and `C`. -/
theorem null_control_AC_mul :
    mul ((MA, coboundary MA v0Null) : Aff ℤ)
        ((MC, coboundary MC v0Null) : Aff ℤ) =
      (MA * MC, coboundary (MA * MC) v0Null) :=
  coboundary_mul MA MC v0Null

/-- Common fixed point of the `A` null-control lift: `-v₀ = (-1,-2)`. -/
theorem null_control_fixed_point_MA :
    MA *ᵥ (-v0Null) + coboundary MA v0Null = -v0Null :=
  coboundary_fixed_point MA v0Null

theorem null_control_fixed_point_MC :
    MC *ᵥ (-v0Null) + coboundary MC v0Null = -v0Null :=
  coboundary_fixed_point MC v0Null

/-- Mod-`p` specialization of right conjugation for `SL₂(ZMod p) ⋉ (ZMod p)²`. -/
theorem conj_right_mod_p (p : ℕ) (g : Aff (ZMod p)) (v0 : Fin 2 → ZMod p) :
    mul (mul (inv (translation v0)) g) (translation v0) =
      (g.1, g.2 + coboundary g.1 v0) :=
  conj_right_eq_coboundary g v0

/-- Concrete mod-5 specialization of the null-control fixed point:
`-v₀ = (4,3) mod 5` is fixed by the lifted generator `(MA, (MA-I)v₀)` with
`v₀ = (1,2)`. -/
def castVec5 (v : Fin 2 → ℤ) : Fin 2 → ZMod 5 := fun i => (v i : ZMod 5)

theorem null_control_fixed_point_MA_mod5 :
    (MA.map (Int.cast : ℤ → ZMod 5)) *ᵥ ![4, 3] +
      castVec5 (coboundary MA v0Null) = ![4, 3] := by
  decide

end AffineCoboundaryInvariance
