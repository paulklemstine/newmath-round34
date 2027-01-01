import Mathlib
import BerggrenZeta.QuaternionX011

/-!
# Brandt matrices for `B_{11,∞}` and commutativity of the Hecke operators at `p = 2, 3, 5`

For the maximal order `O = ⟨1, i, (1+j)/2, (i+k)/2⟩` of the definite
quaternion algebra `B_{11,∞}` (`B = (-1,-11)`), the class number is `h(O) = 2`
(the two classes are represented by the integral quaternary forms `Q0`, `Q1`
of `BerggrenZeta.QuaternionX011`).  Ordering the classes as

* class `0`: the principal class, represented by `O` (`Q0`);
* class `1`: the nonprincipal class, represented by a right ideal of reduced
  norm `2` (`Q1`),

the Brandt matrices `B(p)` acting on normalized theta series are

```
B(2) = [[1, 2], [3, 0]]
B(3) = [[2, 2], [3, 1]]
B(5) = [[4, 2], [3, 3]]
```

Each `B(p)` has row sums `p + 1`, trace `p + 1 + a_p(f11)` and determinant
`(p + 1) * a_p(f11)`, where `f11 = η(τ)² η(11τ)²` has Hecke eigenvalues
`a_2 = -2`, `a_3 = -1`, `a_5 = 1`.  The common right eigenvectors of
`Matrix.mulVec` are

* `eisVec = (1, 1)` with eigenvalue `p + 1` (Eisenstein / row-sum vector);
* `cuspVec = (2, -3)` with eigenvalue `a_p` (cuspidal eigenvector).

The common *left* eigenvectors (i.e. eigenvectors of `B(p)ᵀ`, which are the
coefficient vectors of the Eisenstein and cusp eigenforms in the basis of the
two class theta series) are `eisDualVec = (3, 2)` with eigenvalue `p + 1` and
`cuspDualVec = (1, -1)` with eigenvalue `a_p`.  In particular the Eisenstein
theta coefficient vector is proportional to `(3/5, 2/5)` and the cusp theta
coefficient vector to `(1/4, -1/4)`, matching
`Θ(Q0) = E + (8/5) f11`, `Θ(Q1) = E - (12/5) f11` of
`QuaternionX011.lean`.

## Derivation (finite quaternion arithmetic, no analytic input)

The entries can be read off from the theta series of the two ideal classes.
For `p` prime, the normalized theta series `Θ_i(n)` count elements of the
`i`-th ideal class of norm `n · N(I_i)`.  At `n = 1`,
`Θ_0(1) = |O^×| = 4` (the units are `±1, ±i`) and `Θ_1(1) = 0` (the
nonprincipal class contains no element of norm equal to the ideal norm).  The
Hecke operator acts by `(T_p Θ)_i(n) = Θ_i(pn) + p [p | n] Θ_i(n/p)`, and
`(T_p Θ)_i(n) = ∑_j B(p)_{ij} Θ_j(n)`.  Evaluating at `n = 1` gives
`B(p)_{i0} = Θ_i(p) / 4`, and the row sum is `p + 1`, so
`B(p)_{i1} = p + 1 - B(p)_{i0}`.  The exact representation counts in the box
`[-2, 2]^4` are

```
p    Θ_0(p) = r_Q0(p)    Θ_1(p) = r_Q1(p)    B(p)_{00}   B(p)_{10}
2    4                    12                  1            3
3    8                    12                  2            3
5    16                   12                  4            3
```

For `p = 2, 3` these are `QuaternionX011.repCount_Q0_2/3` and
`repCount_Q1_2/3`; for `p = 5` they are `repCount_Q0_5` and `repCount_Q1_5`
below, with `Q0_coord_bounds_of_eq_five` / `Q1_coord_bounds_of_eq_five`
proving that all integer representations of `5` lie in the same box.
Independently, the right ideals of index `p²` in representatives of the two
classes were enumerated directly (`F_p`-subspaces of `O/pO` stable under right
multiplication by `O`, classified by normalized theta series), giving exactly
the matrices above.

## What is proved here

* `B2_mul_B3_eq_B3_mul_B2`, `B2_mul_B5_eq_B5_mul_B2`,
  `B3_mul_B5_eq_B5_mul_B3` (and the bundled `pairwise_commute`);
* common Eisenstein and cusp right eigenvectors with eigenvalues `p + 1` and
  `a_p ∈ {-2, -1, 1}`, plus the corresponding left eigenvectors;
* `trace` and `det` values, and the Ramanujan–Petersson bounds
  `a_p² ≤ 4p` for `p = 2, 3, 5`;
* the certified representation counts at `p = 5` and the theta-vector
  identities `B(p) *ᵥ thetaAt1 = thetaVecP`.

## Honest scope

Only the finite algebra of the Brandt matrices and the finite representation
counts in the box `[-2, 2]^4` are formalized.  The analytic Hecke theory, the
modularity of the theta series, and the identification of the global Hecke
eigenvalues with the coefficients of `η(τ)² η(11τ)²` are classical inputs not
formalized here (the first four coefficients are in `QuaternionX011.lean`).
-/

namespace BerggrenZeta.BrandtHeckeCommutativity

open Matrix
open scoped BigOperators

/-! ## The three Brandt matrices and the Hecke eigenvalues -/

/-- Integer `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- The Brandt matrix `B(2)` at the prime `2`. -/
def B2 : M2 := !![1, 2; 3, 0]

/-- The Brandt matrix `B(3)` at the prime `3`. -/
def B3 : M2 := !![2, 2; 3, 1]

/-- The Brandt matrix `B(5)` at the prime `5`. -/
def B5 : M2 := !![4, 2; 3, 3]

/-- The Hecke eigenvalue `a_2(f11) = -2` of `f11 = η(τ)² η(11τ)²`. -/
def a2 : ℤ := -2

/-- The Hecke eigenvalue `a_3(f11) = -1` of `f11 = η(τ)² η(11τ)²`. -/
def a3 : ℤ := -1

/-- The Hecke eigenvalue `a_5(f11) = 1` of `f11 = η(τ)² η(11τ)²`. -/
def a5 : ℤ := 1

/-- The right Eisenstein eigenvector `(1, 1)`. -/
def eisVec : Fin 2 → ℤ := ![1, 1]

/-- The right cuspidal eigenvector `(2, -3)`. -/
def cuspVec : Fin 2 → ℤ := ![2, -3]

/-- The left Eisenstein eigenvector `(3, 2)` (theta coefficient vector
proportional to `(3/5, 2/5)`). -/
def eisDualVec : Fin 2 → ℤ := ![3, 2]

/-- The left cuspidal eigenvector `(1, -1)` (theta coefficient vector
proportional to `(1/4, -1/4)`). -/
def cuspDualVec : Fin 2 → ℤ := ![1, -1]

/-! ## Pairwise commutativity -/

theorem B2_mul_B3_eq_B3_mul_B2 : B2 * B3 = B3 * B2 := by decide

theorem B2_mul_B5_eq_B5_mul_B2 : B2 * B5 = B5 * B2 := by decide

theorem B3_mul_B5_eq_B5_mul_B3 : B3 * B5 = B5 * B3 := by decide

/-- The three Brandt matrices commute pairwise. -/
theorem pairwise_commute :
    B2 * B3 = B3 * B2 ∧ B2 * B5 = B5 * B2 ∧ B3 * B5 = B5 * B3 := by
  exact ⟨B2_mul_B3_eq_B3_mul_B2, B2_mul_B5_eq_B5_mul_B2, B3_mul_B5_eq_B5_mul_B3⟩

/-! ## Common right eigenvectors -/

theorem B2_mulVec_eisVec : B2 *ᵥ eisVec = 3 • eisVec := by decide

theorem B3_mulVec_eisVec : B3 *ᵥ eisVec = 4 • eisVec := by decide

theorem B5_mulVec_eisVec : B5 *ᵥ eisVec = 6 • eisVec := by decide

/-- `(1,1)` is a common right eigenvector with eigenvalue `p + 1`. -/
theorem common_eisenstein_eigenvector :
    B2 *ᵥ eisVec = (2 + 1) • eisVec ∧
    B3 *ᵥ eisVec = (3 + 1) • eisVec ∧
    B5 *ᵥ eisVec = (5 + 1) • eisVec := by
  exact ⟨B2_mulVec_eisVec, B3_mulVec_eisVec, B5_mulVec_eisVec⟩

theorem B2_mulVec_cuspVec : B2 *ᵥ cuspVec = a2 • cuspVec := by decide

theorem B3_mulVec_cuspVec : B3 *ᵥ cuspVec = a3 • cuspVec := by decide

theorem B5_mulVec_cuspVec : B5 *ᵥ cuspVec = a5 • cuspVec := by decide

/-- `(2,-3)` is a common right eigenvector with eigenvalue `a_p(f11)`. -/
theorem common_cusp_eigenvector :
    B2 *ᵥ cuspVec = a2 • cuspVec ∧
    B3 *ᵥ cuspVec = a3 • cuspVec ∧
    B5 *ᵥ cuspVec = a5 • cuspVec := by
  exact ⟨B2_mulVec_cuspVec, B3_mulVec_cuspVec, B5_mulVec_cuspVec⟩

/-- The two right eigenvectors are linearly independent:
`det [[1,2],[1,-3]] = -5 ≠ 0`. -/
theorem eisVec_cuspVec_linIndep :
    Matrix.det !![eisVec 0, cuspVec 0; eisVec 1, cuspVec 1] = -5 := by decide

theorem eisVec_cuspVec_linIndep_ne_zero :
    Matrix.det !![eisVec 0, cuspVec 0; eisVec 1, cuspVec 1] ≠ 0 := by
  rw [eisVec_cuspVec_linIndep]
  norm_num

/-! ## Common left eigenvectors (theta coefficient vectors) -/

theorem B2_transpose_mulVec_eisDual :
    B2.transpose *ᵥ eisDualVec = 3 • eisDualVec := by decide

theorem B3_transpose_mulVec_eisDual :
    B3.transpose *ᵥ eisDualVec = 4 • eisDualVec := by decide

theorem B5_transpose_mulVec_eisDual :
    B5.transpose *ᵥ eisDualVec = 6 • eisDualVec := by decide

theorem B2_transpose_mulVec_cuspDual :
    B2.transpose *ᵥ cuspDualVec = a2 • cuspDualVec := by decide

theorem B3_transpose_mulVec_cuspDual :
    B3.transpose *ᵥ cuspDualVec = a3 • cuspDualVec := by decide

theorem B5_transpose_mulVec_cuspDual :
    B5.transpose *ᵥ cuspDualVec = a5 • cuspDualVec := by decide

/-- The class theta coefficient vector of the Eisenstein series is
proportional to `(3/5, 2/5)`; here we record the integral proportionality
`(3, 2)` and its eigenvalue `p + 1`. -/
theorem common_eisenstein_left_eigenvector :
    B2.transpose *ᵥ eisDualVec = (2 + 1) • eisDualVec ∧
    B3.transpose *ᵥ eisDualVec = (3 + 1) • eisDualVec ∧
    B5.transpose *ᵥ eisDualVec = (5 + 1) • eisDualVec :=
  ⟨B2_transpose_mulVec_eisDual, B3_transpose_mulVec_eisDual,
    B5_transpose_mulVec_eisDual⟩

theorem common_cusp_left_eigenvector :
    B2.transpose *ᵥ cuspDualVec = a2 • cuspDualVec ∧
    B3.transpose *ᵥ cuspDualVec = a3 • cuspDualVec ∧
    B5.transpose *ᵥ cuspDualVec = a5 • cuspDualVec :=
  ⟨B2_transpose_mulVec_cuspDual, B3_transpose_mulVec_cuspDual,
    B5_transpose_mulVec_cuspDual⟩

/-! ## Traces, determinants, and Hecke eigenvalues -/

theorem B2_trace : B2.trace = 1 := by decide
theorem B2_det : B2.det = -6 := by decide
theorem B3_trace : B3.trace = 3 := by decide
theorem B3_det : B3.det = -4 := by decide
theorem B5_trace : B5.trace = 7 := by decide
theorem B5_det : B5.det = 6 := by decide

/-- `trace B(p) = p + 1 + a_p`. -/
theorem trace_eq_p_add_one_add_ap :
    B2.trace = 2 + 1 + a2 ∧
    B3.trace = 3 + 1 + a3 ∧
    B5.trace = 5 + 1 + a5 := by
  rw [B2_trace, B3_trace, B5_trace]
  simp [a2, a3, a5]

/-- `det B(p) = (p + 1) * a_p`. -/
theorem det_eq_p_add_one_mul_ap :
    B2.det = (2 + 1) * a2 ∧
    B3.det = (3 + 1) * a3 ∧
    B5.det = (5 + 1) * a5 := by
  rw [B2_det, B3_det, B5_det]
  simp [a2, a3, a5]

/-! ## Ramanujan–Petersson bounds `a_p² ≤ 4p` -/

theorem ramanujan_petersson_2 : a2 ^ 2 ≤ 4 * 2 := by norm_num [a2]

theorem ramanujan_petersson_3 : a3 ^ 2 ≤ 4 * 3 := by norm_num [a3]

theorem ramanujan_petersson_5 : a5 ^ 2 ≤ 4 * 5 := by norm_num [a5]

/-- Ramanujan–Petersson bounds at `p = 2, 3, 5` together. -/
theorem ramanujan_petersson_all :
    a2 ^ 2 ≤ 4 * 2 ∧ a3 ^ 2 ≤ 4 * 3 ∧ a5 ^ 2 ≤ 4 * 5 :=
  ⟨ramanujan_petersson_2, ramanujan_petersson_3, ramanujan_petersson_5⟩

/-- The explicit determinant values show the scaled eigenvalues, e.g.
`det B(2) = 3 * (-2) = -6`. -/
theorem B2_eigenvalue_product : (3 : ℤ) * (-2) = -6 := by norm_num

/-! ## Exact representation counts at `n = 5` and theta vectors -/

/-! The representation counts at `n = 5` in the box `[-2,2]^4`. -/

set_option maxRecDepth 100000 in
theorem repCount_Q0_5 :
    BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 5 = 16 := by
  decide

set_option maxRecDepth 100000 in
theorem repCount_Q1_5 :
    BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 5 = 12 := by
  decide

/-- Every integer representation of `5` by `Q0` lies in the box
`{-2,-1,0,1,2}^4` used by `QuaternionX011.repCount`. -/
lemma Q0_coord_bounds_of_eq_five {x1 x2 x3 x4 : ℤ}
    (h : BerggrenZeta.QuaternionX011.Q0 x1 x2 x3 x4 = 5) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -1 ≤ x3 ∧ x3 ≤ 1 ∧ -1 ≤ x4 ∧ x4 ≤ 1 := by
  have h4 := BerggrenZeta.QuaternionX011.four_mul_Q0 x1 x2 x3 x4
  have hsum : (2 * x1 + x3) ^ 2 + (2 * x2 + x4) ^ 2 +
      11 * x3 ^ 2 + 11 * x4 ^ 2 = 20 := by
    rw [h] at h4
    norm_num at h4
    exact h4.symm
  have h13 : (2 * x1 + x3) ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg (2 * x2 + x4 : ℤ), sq_nonneg (x3 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h24 : (2 * x2 + x4) ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (x3 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h3 : 11 * x3 ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg (2 * x1 + x3 : ℤ), sq_nonneg (2 * x2 + x4 : ℤ),
      sq_nonneg (x4 : ℤ)]
  have h4' : 11 * x4 ^ 2 ≤ 20 := by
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
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x1 ≤ -3 := by omega
      have ht : 2 * x1 + x3 ≤ -5 := by omega
      nlinarith [sq_nonneg (2 * x1 + x3 + 5 : ℤ)]
    · by_contra hx
      have hx' : 3 ≤ x1 := by omega
      have ht : 5 ≤ 2 * x1 + x3 := by omega
      nlinarith [sq_nonneg (2 * x1 + x3 - 5 : ℤ)]
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x2 ≤ -3 := by omega
      have ht : 2 * x2 + x4 ≤ -5 := by omega
      nlinarith [sq_nonneg (2 * x2 + x4 + 5 : ℤ)]
    · by_contra hx
      have hx' : 3 ≤ x2 := by omega
      have ht : 5 ≤ 2 * x2 + x4 := by omega
      nlinarith [sq_nonneg (2 * x2 + x4 - 5 : ℤ)]
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, hx4.1, hx4.2⟩

/-- Every integer representation of `5` by `Q1` lies in the box
`{-2,-1,0,1,2}^4` used by `QuaternionX011.repCount`. -/
lemma Q1_coord_bounds_of_eq_five {x1 x2 x3 x4 : ℤ}
    (h : BerggrenZeta.QuaternionX011.Q1 x1 x2 x3 x4 = 5) :
    -2 ≤ x1 ∧ x1 ≤ 2 ∧ -2 ≤ x2 ∧ x2 ≤ 2 ∧
      -1 ≤ x3 ∧ x3 ≤ 1 ∧ -1 ≤ x4 ∧ x4 ≤ 1 := by
  have h8 := BerggrenZeta.QuaternionX011.eight_mul_Q1 x1 x2 x3 x4
  have hsum : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 +
      (4 * x2 + 3 * x3 + 2 * x4) ^ 2 + 11 * x3 ^ 2 + 11 * x4 ^ 2 = 40 := by
    rw [h] at h8
    norm_num at h8
    exact h8.symm
  have hB1 : (4 * x1 + 4 * x2 + 2 * x3 + x4) ^ 2 ≤ 40 := by
    nlinarith [sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ),
      sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have hB2 : (4 * x2 + 3 * x3 + 2 * x4) ^ 2 ≤ 40 := by
    nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
      sq_nonneg (x3 : ℤ), sq_nonneg (x4 : ℤ)]
  have h3 : 11 * x3 ^ 2 ≤ 40 := by
    nlinarith [sq_nonneg (4 * x1 + 4 * x2 + 2 * x3 + x4 : ℤ),
      sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 : ℤ), sq_nonneg (x4 : ℤ)]
  have h4' : 11 * x4 ^ 2 ≤ 40 := by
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
  have hx2 : -2 ≤ x2 ∧ x2 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x2 ≤ -3 := by omega
      have ht : 4 * x2 + 3 * x3 + 2 * x4 ≤ -7 := by omega
      nlinarith [sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 + 7 : ℤ)]
    · by_contra hx
      have hx' : 3 ≤ x2 := by omega
      have ht : 7 ≤ 4 * x2 + 3 * x3 + 2 * x4 := by omega
      nlinarith [sq_nonneg (4 * x2 + 3 * x3 + 2 * x4 - 7 : ℤ)]
  have h11 := BerggrenZeta.QuaternionX011.eleven_mul_Q1_le x1 x2 x3 x4
  rw [h] at h11
  have hx1 : -2 ≤ x1 ∧ x1 ≤ 2 := by
    constructor
    · by_contra hx
      have hx' : x1 ≤ -3 := by omega
      nlinarith [sq_nonneg (x1 + 3 : ℤ)]
    · by_contra hx
      have hx' : 3 ≤ x1 := by omega
      nlinarith [sq_nonneg (x1 - 3 : ℤ)]
  exact ⟨hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, hx4.1, hx4.2⟩

/-- The class theta coefficient vector at `n = 1`:
`(r_Q0(1), r_Q1(1)) = (4, 0)`. -/
def thetaAt1 : Fin 2 → ℤ := ![4, 0]

/-- The class theta coefficient vector at `n = 2`:
`(r_Q0(2), r_Q1(2)) = (4, 12)`. -/
def thetaVec2 : Fin 2 → ℤ := ![4, 12]

/-- The class theta coefficient vector at `n = 3`:
`(r_Q0(3), r_Q1(3)) = (8, 12)`. -/
def thetaVec3 : Fin 2 → ℤ := ![8, 12]

/-- The class theta coefficient vector at `n = 5`:
`(r_Q0(5), r_Q1(5)) = (16, 12)`. -/
def thetaVec5 : Fin 2 → ℤ := ![16, 12]

theorem thetaVec2_eq_repCount :
    thetaVec2 =
      ![ (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 2 : ℤ),
         (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 2 : ℤ)] := by
  simp [thetaVec2, BerggrenZeta.QuaternionX011.repCount_Q0_2,
    BerggrenZeta.QuaternionX011.repCount_Q1_2]

theorem thetaVec3_eq_repCount :
    thetaVec3 =
      ![ (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 3 : ℤ),
         (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 3 : ℤ)] := by
  simp [thetaVec3, BerggrenZeta.QuaternionX011.repCount_Q0_3,
    BerggrenZeta.QuaternionX011.repCount_Q1_3]

theorem thetaVec5_eq_repCount :
    thetaVec5 =
      ![ (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 5 : ℤ),
         (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 5 : ℤ)] := by
  simp [thetaVec5, repCount_Q0_5, repCount_Q1_5]

/-- The first column of `B(p)` is `Θ(p) / 4`, i.e. `B(p)` times the
`n = 1` theta vector `(4, 0)` gives the `n = p` theta vector. -/
theorem B2_mulVec_thetaAt1 : B2 *ᵥ thetaAt1 = thetaVec2 := by decide

theorem B3_mulVec_thetaAt1 : B3 *ᵥ thetaAt1 = thetaVec3 := by decide

theorem B5_mulVec_thetaAt1 : B5 *ᵥ thetaAt1 = thetaVec5 := by decide

/-- Hecke action on the `n = 2` coefficient vector at `p = 2`:
`B(2) * Θ(2) = (28, 12)`. -/
theorem B2_mulVec_thetaVec2_numeric : B2 *ᵥ thetaVec2 = ![28, 12] := by decide

/-- Hecke action on the `n = 2` coefficient vector at `p = 2`:
`B(2) * Θ(2) = Θ(4) + 2 Θ(1)`. -/
theorem B2_mulVec_thetaVec2 :
    B2 *ᵥ thetaVec2 =
      ![ (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 4 : ℤ) +
           2 * (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q0 1 : ℤ),
         (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 4 : ℤ) +
           2 * (BerggrenZeta.QuaternionX011.repCount BerggrenZeta.QuaternionX011.Q1 1 : ℤ)] := by
  rw [B2_mulVec_thetaVec2_numeric]
  simp [BerggrenZeta.QuaternionX011.repCount_Q0_1,
    BerggrenZeta.QuaternionX011.repCount_Q1_1,
    BerggrenZeta.QuaternionX011.repCount_Q0_4,
    BerggrenZeta.QuaternionX011.repCount_Q1_4]

end BerggrenZeta.BrandtHeckeCommutativity
