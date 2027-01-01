import Mathlib
import BerggrenZeta.E8HarmonicTower

/-!
# General-dimension zonal Gegenbauer harmonics and the `d = 24` (`Λ₂₄`) instantiation

This module generalizes `BerggrenZeta.E8HarmonicTower` from `ℝ^8` (`λ = 3`)
to arbitrary dimension `d ≥ 3`, with `λ = (d - 2)/2`.

For `v : Fin d → ℝ` write `dot u v = ∑ i, u i * v i` and
`normSq v = ∑ i, v i ^ 2`.  The rising factorial is
`rising x n = x (x+1) ⋯ (x+n-1)`, and the degree-`k` zonal Gegenbauer
coefficients are

```
cD d k m = (-1)^m * (λ)_{k-m} * 2^(k-2m) / (m! * (k-2m)!),   λ = (d-2)/2.
```

The zonal polynomial is

```
Z d k u v = ∑_{m=0}^{⌊k/2⌋} cD d k m * (dot u v)^(k-2m) * (normSq v)^m.
```

For `d = 8`, `cD 8 k m = (-1)^m (k-m+2)! 2^(k-2m) / (2 m! (k-2m)!)`, which is
exactly `BerggrenZeta.E8HarmonicTower.c k m`; for `d = 24`, `λ = 11`.

## Main results

1. **Coefficient recurrence** (`cD_recurrence`):
   for `d ≥ 3` and `2(m+1) ≤ k`,

   ```
   (k-2m)(k-2m-1) cD d k m + 2(m+1)(2k-2m+d-4) cD d k (m+1) = 0.
   ```

2. **Formal Laplacian of a monomial** (`laplacianPoly_monomial`): for a unit
   `u` (`∑ i, u i ^ 2 = 1`),

   ```
   Δ_d (s^a r^b) = a(a-1) s^(a-2) r^b + 2 b (2a + 2b + d - 2) s^a r^(b-1),
   ```

   where `s = dotPoly u` and `r = normSqPoly d`.  (For `d = 8`,
   `2b(2a+2b+6) = 4b(a+b+3)`, matching `E8HarmonicTower`.)

3. **General-`k` harmonicity** (`laplacianPoly_Zpoly`): for every `d ≥ 3`,
   every `k : ℕ` and every unit `u : Fin d → ℝ`,

   ```
   laplacianPoly d (Zpoly d k u) = 0.
   ```

   Its pointwise form is `eval_laplacianPoly_Zpoly`.

4. **Explicit `d = 24` (`λ = 11`, Leech `Λ₂₄`) instantiation**:
   `c24`, `Z24`, `Zpoly24`, `laplacianPoly24`, and
   `laplacianPoly_Zpoly24 : laplacianPoly24 (Zpoly24 k u) = 0` for every
   `k : ℕ` and every unit `u : Fin 24 → ℝ`.  The degree-2 witness is
   `P2_24 u v = 264 * (u·v)^2 - 11 * ‖v‖^2`, proved equal to `Z 24 2 u v`
   (`P2_24_eq_Z24`) and harmonic (`laplacianPoly_P2_24`).

## Honest scope

This is the finite polynomial differential algebra of the zonal harmonics.
No analytic Leech theta-series modularity, no construction of the 24-dimensional
Leech lattice, and no spherical-design or shell-counting statements are
formalized here; `SymplecticHermiteLadder.lean` records the cited Leech
invariants `(rank 24, det 1, minNormSq 4)`.
-/

open MvPolynomial
open scoped BigOperators
open scoped RealInnerProductSpace
open scoped InnerProductSpace

namespace BerggrenZeta.Gegenbauer24DTower

/-! ## Rising factorial and general Gegenbauer coefficients -/

/-- Rising factorial `(x)_n = x (x+1) ⋯ (x+n-1)`. -/
noncomputable def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rising x n * (x + n)

lemma rising_succ (x : ℝ) (n : ℕ) :
    rising x (n + 1) = rising x n * (x + n) := rfl

/-- The Gegenbauer parameter `λ = (d - 2)/2`. -/
noncomputable def lambdaD (d : ℕ) : ℝ := ((d : ℝ) - 2) / 2

/-- The degree-`k` zonal Gegenbauer coefficient in dimension `d`:
`cD d k m = (-1)^m (λ)_{k-m} 2^{k-2m} / (m! (k-2m)!)`, `λ = (d-2)/2`. -/
noncomputable def cD (d k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    ((rising (lambdaD d) (k - m) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (k - 2 * m) : ℝ))) *
      (2 : ℝ) ^ (k - 2 * m))

/-- Exact coefficient recurrence in dimension `d ≥ 3`:
`(k-2m)(k-2m-1) c_{k,m}^{(d)}
 + 2(m+1)(2k-2m+d-4) c_{k,m+1}^{(d)} = 0`. -/
lemma cD_recurrence (d k m : ℕ) (hd : 3 ≤ d) (hm : 2 * (m + 1) ≤ k) :
    ((k - 2 * m : ℕ) : ℝ) * ((k - 2 * m - 1 : ℕ) : ℝ) * cD d k m
      + 2 * ((m + 1 : ℕ) : ℝ) *
          ((2 * k - 2 * m + d - 4 : ℕ) : ℝ) * cD d k (m + 1) = 0 := by
  have h2 : k - 2 * (m + 1) = k - 2 * m - 2 := by omega
  have htop : k - (m + 1) = k - m - 1 := by omega
  have hkm : k - m = (k - m - 1) + 1 := by omega
  have hfacA : Nat.factorial (k - 2 * m) =
      (k - 2 * m) * (k - 2 * m - 1) * Nat.factorial (k - 2 * m - 2) := by
    have step : Nat.factorial (k - 2 * m - 1) =
        (k - 2 * m - 1) * Nat.factorial (k - 2 * m - 2) := by
      have h2' : k - 2 * m - 1 = (k - 2 * m - 2) + 1 := by omega
      conv_lhs => rw [h2']
      rw [Nat.factorial_succ, ← h2']
    have h1 : k - 2 * m = (k - 2 * m - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [Nat.factorial_succ, ← h1, step]
    ring
  have hfacM : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
  have hProdA_ne : ((((k - 2 * m) * (k - 2 * m - 1) *
      Nat.factorial (k - 2 * m - 2)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero (show k - 2 * m ≠ 0 by omega)
      (show k - 2 * m - 1 ≠ 0 by omega)) (Nat.factorial_ne_zero _))
  have hpow : (2 : ℝ) ^ (k - 2 * m) = 4 * (2 : ℝ) ^ (k - 2 * m - 2) := by
    have hA : k - 2 * m = (k - 2 * m - 2) + 2 := by omega
    conv_lhs => rw [hA]
    rw [pow_add]
    ring
  have hr : rising (lambdaD d) (k - m) =
      rising (lambdaD d) (k - m - 1) * (lambdaD d + ((k - m - 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [hkm]
    rw [rising_succ]
  have hlam : lambdaD d + ((k - m - 1 : ℕ) : ℝ) =
      ((2 * k - 2 * m + d - 4 : ℕ) : ℝ) / 2 := by
    unfold lambdaD
    have hnat : 2 * k - 2 * m + d - 4 = (d - 2) + 2 * (k - m - 1) := by omega
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]
      simp
    rw [hnat, Nat.cast_add, Nat.cast_mul, hd2]
    push_cast
    ring
  unfold cD
  rw [h2, hfacA, hfacM, hpow, hr, htop]
  rw [show (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ m * (-1) from pow_succ (-1) m]
  rw [hlam]
  field_simp [hProdA_ne]
  push_cast
  ring

/-! ## Dot product, norm squared, and zonal polynomials -/

/-- Coordinate vectors in `ℝ^d`. -/
abbrev V (d : ℕ) := Fin d → ℝ

/-- The standard dot product on `Fin d → ℝ`. -/
noncomputable def dot {d : ℕ} (u v : V d) : ℝ := ∑ i : Fin d, u i * v i

/-- The squared Euclidean norm on `Fin d → ℝ`. -/
noncomputable def normSq {d : ℕ} (v : V d) : ℝ := ∑ i : Fin d, v i ^ 2

/-- The zonal polynomial `Z_u^{(k,d)}(v)`:
`∑_{m=0}^{⌊k/2⌋} cD d k m * (u·v)^(k-2m) * ‖v‖^(2m)`. -/
noncomputable def Z (d k : ℕ) (u v : V d) : ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), cD d k m * (dot u v) ^ (k - 2 * m) * (normSq v) ^ m

/-- The linear form `u · X = ∑ i, u_i X_i` in `ℝ[X_0,…,X_{d-1}]`. -/
noncomputable def dotPoly {d : ℕ} (u : V d) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, C (u i) * X i

/-- The quadratic form `‖X‖^2 = ∑ i, X_i^2` in `ℝ[X_0,…,X_{d-1}]`. -/
noncomputable def normSqPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, X i ^ 2

/-- The polynomial `Z_u^{(k,d)} ∈ ℝ[X_0,…,X_{d-1}]`. -/
noncomputable def Zpoly (d k : ℕ) (u : V d) : MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1),
    C (cD d k m) * dotPoly u ^ (k - 2 * m) * (normSqPoly d) ^ m

/-- Evaluating `Zpoly d k u` at `v` gives the zonal polynomial `Z d k u v`. -/
lemma eval_Zpoly (d k : ℕ) (u v : V d) :
    MvPolynomial.eval v (Zpoly d k u) = Z d k u v := by
  simp [Zpoly, Z, dotPoly, normSqPoly, dot, normSq]

/-- The formal `d`-dimensional Laplacian on `ℝ[X_0,…,X_{d-1}]`. -/
noncomputable def laplacianPoly (d : ℕ)
    (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, pderiv i (pderiv i P)

/-! ## Formal partial derivatives of the building blocks -/

lemma pderiv_dotPoly {d : ℕ} (u : V d) (i : Fin d) :
    pderiv i (dotPoly u) = C (u i) := by
  unfold dotPoly
  rw [map_sum]
  simp only [pderiv_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pderiv_normSqPoly (d : ℕ) (i : Fin d) :
    pderiv i (normSqPoly d) = (2 : MvPolynomial (Fin d) ℝ) * X i := by
  unfold normSqPoly
  rw [map_sum]
  simp only [pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pderiv_dotPoly_pow {d : ℕ} (u : V d) (i : Fin d) (a : ℕ) :
    pderiv i (dotPoly u ^ a) = C (a : ℝ) * dotPoly u ^ (a - 1) * C (u i) := by
  rw [pderiv_pow, pderiv_dotPoly]
  simp only [map_natCast, mul_assoc]

lemma pderiv_normSqPoly_pow (d : ℕ) (i : Fin d) (b : ℕ) :
    pderiv i (normSqPoly d ^ b) =
      C (2 * (b : ℝ)) * X i * normSqPoly d ^ (b - 1) := by
  rw [pderiv_pow, pderiv_normSqPoly]
  have hb : (b : MvPolynomial (Fin d) ℝ) = C (b : ℝ) := (map_natCast C b).symm
  have h2 : (2 : MvPolynomial (Fin d) ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
  rw [hb, h2]
  have hm : (C (b : ℝ) : MvPolynomial (Fin d) ℝ) * C (2 : ℝ) = C (2 * (b : ℝ)) := by
    rw [← map_mul]
    ring_nf
  calc
    C (b : ℝ) * normSqPoly d ^ (b - 1) * (C (2 : ℝ) * X i)
        = (C (b : ℝ) * C (2 : ℝ)) * X i * normSqPoly d ^ (b - 1) := by ring
    _ = C (2 * (b : ℝ)) * X i * normSqPoly d ^ (b - 1) := by rw [hm]

lemma pderiv_pderiv_dotPoly_pow {d : ℕ} (u : V d) (i : Fin d) (a : ℕ) :
    pderiv i (pderiv i (dotPoly u ^ a)) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) * dotPoly u ^ (a - 2) := by
  rw [pderiv_dotPoly_pow, mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_C, mul_zero, add_zero,
    pderiv_dotPoly_pow]
  have hexp : a - 1 - 1 = a - 2 := by omega
  rw [hexp]
  have hc : (C (a : ℝ) : MvPolynomial (Fin d) ℝ) * C ((a - 1 : ℕ) : ℝ) *
        C (u i) * C (u i) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) := by
    rw [← map_mul, ← map_mul, ← map_mul, map_pow, sq, ← map_mul, ← map_mul]
    congr 1
    push_cast
    ring
  rw [← hc]
  ring

lemma pderiv_pderiv_normSqPoly_pow (d : ℕ) (i : Fin d) (b : ℕ) :
    pderiv i (pderiv i (normSqPoly d ^ b)) =
      C (2 * (b : ℝ)) * normSqPoly d ^ (b - 1)
      + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * X i ^ 2 * normSqPoly d ^ (b - 2) := by
  rw [pderiv_normSqPoly_pow]
  have h : C (2 * (b : ℝ)) * X i * normSqPoly d ^ (b - 1)
      = C (2 * (b : ℝ)) * (X i * normSqPoly d ^ (b - 1)) := by ring
  rw [h, pderiv_C_mul, pderiv_mul, pderiv_X_self, one_mul, pderiv_normSqPoly_pow]
  have hexp : (b - 1) - 1 = b - 2 := by omega
  rw [hexp]
  have hc : (C (2 * (b : ℝ)) : MvPolynomial (Fin d) ℝ) * C (2 * ((b - 1 : ℕ) : ℝ)) =
      C (((4 * (b * (b - 1)) : ℕ) : ℝ)) := by
    rw [← map_mul]
    congr 1
    push_cast
    ring
  calc
    C (2 * (b : ℝ)) * (normSqPoly d ^ (b - 1)
        + X i * (C (2 * ((b - 1 : ℕ) : ℝ)) * X i * normSqPoly d ^ (b - 2)))
      = C (2 * (b : ℝ)) * normSqPoly d ^ (b - 1)
        + (C (2 * (b : ℝ)) * C (2 * ((b - 1 : ℕ) : ℝ))) * X i ^ 2 *
          normSqPoly d ^ (b - 2) := by ring
    _ = C (2 * (b : ℝ)) * normSqPoly d ^ (b - 1)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * X i ^ 2 * normSqPoly d ^ (b - 2) := by rw [hc]

/-- Exact formal second partial derivative of `dotPoly u ^ a * normSqPoly d ^ b`. -/
lemma pderiv_pderiv_monomial {d : ℕ} (u : V d) (i : Fin d) (a b : ℕ) :
    pderiv i (pderiv i (dotPoly u ^ a * normSqPoly d ^ b)) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) * dotPoly u ^ (a - 2) *
          normSqPoly d ^ b
      + C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) * dotPoly u ^ (a - 1) *
          normSqPoly d ^ (b - 1) * X i
      + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
          normSqPoly d ^ (b - 2) * X i ^ 2
      + C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
  rw [pderiv_pderiv_dotPoly_pow, pderiv_pderiv_normSqPoly_pow, pderiv_dotPoly_pow,
    pderiv_normSqPoly_pow]
  rw [map_pow]
  have hmid : C (((4 * (a * b) : ℕ) : ℝ)) =
      (C (a : ℝ) : MvPolynomial (Fin d) ℝ) * C (2 * (b : ℝ))
      + C (a : ℝ) * C (2 * (b : ℝ)) := by
    rw [← map_mul, ← map_add]
    congr 1
    push_cast
    ring
  rw [hmid]
  ring

/-! ## The formal Laplacian of a monomial -/

lemma sum_C_sq {d : ℕ} (u : V d) (hu : (∑ i : Fin d, u i ^ 2) = 1) :
    (∑ i : Fin d, C ((u i) ^ 2)) = (1 : MvPolynomial (Fin d) ℝ) := by
  rw [← map_sum, hu]
  simp

/-- In dimension `d`, for a unit vector `u`, the formal Laplacian of
`dotPoly u ^ a * normSqPoly d ^ b` is
`a(a-1) s^(a-2) r^b + 2 b (2a + 2b + d - 2) s^a r^(b-1)`. -/
lemma laplacianPoly_monomial {d : ℕ} (u : V d)
    (hu : (∑ i : Fin d, u i ^ 2) = 1) (a b : ℕ) :
    laplacianPoly d (dotPoly u ^ a * normSqPoly d ^ b) =
      C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b
      + C (2 * (b : ℝ) * (2 * (a : ℝ) + 2 * (b : ℝ) + (d : ℝ) - 2)) *
          dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
  unfold laplacianPoly
  rw [Finset.sum_congr rfl (fun i _ => pderiv_pderiv_monomial u i a b)]
  simp only [Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin d, C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) *
        dotPoly u ^ (a - 2) * normSqPoly d ^ b)
      = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b := by
    have hfactor : (∑ i : Fin d, C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) *
          dotPoly u ^ (a - 2) * normSqPoly d ^ b)
        = (C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b) *
            (∑ i : Fin d, C ((u i) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor, sum_C_sq u hu, mul_one]
  have hs2 : (∑ i : Fin d, C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) *
        dotPoly u ^ (a - 1) * normSqPoly d ^ (b - 1) * X i)
      = C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
    have hfactor : (∑ i : Fin d, C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) *
          dotPoly u ^ (a - 1) * normSqPoly d ^ (b - 1) * X i)
        = (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) *
              normSqPoly d ^ (b - 1)) *
            (∑ i : Fin d, C (u i) * X i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor]
    change (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) *
        normSqPoly d ^ (b - 1)) * dotPoly u =
      C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)
    by_cases ha : a = 0
    · subst ha
      simp
    · have hexp : a - 1 + 1 = a := by omega
      calc
        (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) *
              normSqPoly d ^ (b - 1)) * dotPoly u
            = C (((4 * (a * b) : ℕ) : ℝ)) *
                (dotPoly u ^ (a - 1) * dotPoly u) * normSqPoly d ^ (b - 1) := by ring
        _ = C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a *
              normSqPoly d ^ (b - 1) := by
            rw [← pow_succ, hexp]
  have hs3 : (∑ i : Fin d, C (((4 * (b * (b - 1)) : ℕ) : ℝ)) *
        dotPoly u ^ a * normSqPoly d ^ (b - 2) * X i ^ 2)
      = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
    have hfactor : (∑ i : Fin d, C (((4 * (b * (b - 1)) : ℕ) : ℝ)) *
          dotPoly u ^ a * normSqPoly d ^ (b - 2) * X i ^ 2)
        = (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
              normSqPoly d ^ (b - 2)) * (∑ i : Fin d, X i ^ 2) := by
      rw [Finset.mul_sum]
    rw [hfactor]
    change (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
        normSqPoly d ^ (b - 2)) * normSqPoly d =
      C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)
    by_cases hb : b < 2
    · interval_cases b <;> simp
    · have hb2 : 2 ≤ b := by omega
      have hexp : b - 2 + 1 = b - 1 := by omega
      calc
        (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
              normSqPoly d ^ (b - 2)) * normSqPoly d
            = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
                (normSqPoly d ^ (b - 2) * normSqPoly d) := by ring
        _ = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
              normSqPoly d ^ (b - 1) := by
            rw [← pow_succ, hexp]
  have hs4 : (∑ i : Fin d, C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1))
      = C (2 * (b : ℝ) * (d : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
    have hfactor : (∑ i : Fin d, C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1))
        = (C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)) *
            (∑ _i : Fin d, (1 : MvPolynomial (Fin d) ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor]
    have hd : (∑ _i : Fin d, (1 : MvPolynomial (Fin d) ℝ)) = C (d : ℝ) := by simp
    rw [hd]
    have hc : (C (2 * (b : ℝ)) : MvPolynomial (Fin d) ℝ) * C (d : ℝ) =
        C (2 * (b : ℝ) * (d : ℝ)) := by
      rw [← map_mul]
    calc
      (C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)) * C (d : ℝ)
          = (C (2 * (b : ℝ)) * C (d : ℝ)) * dotPoly u ^ a *
              normSqPoly d ^ (b - 1) := by ring
      _ = C (2 * (b : ℝ) * (d : ℝ)) * dotPoly u ^ a *
            normSqPoly d ^ (b - 1) := by rw [hc]
  rw [hs1, hs2, hs3, hs4]
  have hcombine :
      (C (((4 * (a * b) : ℕ) : ℝ)) : MvPolynomial (Fin d) ℝ)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) + C (2 * (b : ℝ) * (d : ℝ))
      = C (2 * (b : ℝ) * (2 * (a : ℝ) + 2 * (b : ℝ) + (d : ℝ) - 2)) := by
    rw [← map_add, ← map_add]
    congr 1
    by_cases hb : b = 0
    · subst hb
      simp
    · have hb1 : 1 ≤ b := by omega
      have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hb1]
        simp
      push_cast
      rw [hsub]
      ring
  calc
    C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b
        + C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)
        + C (2 * (b : ℝ) * (d : ℝ)) * dotPoly u ^ a * normSqPoly d ^ (b - 1)
      = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b
        + (C (((4 * (a * b) : ℕ) : ℝ)) + C (((4 * (b * (b - 1)) : ℕ) : ℝ))
            + C (2 * (b : ℝ) * (d : ℝ))) *
            dotPoly u ^ a * normSqPoly d ^ (b - 1) := by ring
    _ = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly d ^ b
        + C (2 * (b : ℝ) * (2 * (a : ℝ) + 2 * (b : ℝ) + (d : ℝ) - 2)) *
            dotPoly u ^ a * normSqPoly d ^ (b - 1) := by
          rw [hcombine]

/-! ## Linearity of the formal Laplacian -/

lemma laplacianPoly_sum (d : ℕ) (s : Finset ℕ)
    (f : ℕ → MvPolynomial (Fin d) ℝ) :
    laplacianPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, laplacianPoly d (f i) := by
  unfold laplacianPoly
  simp_rw [map_sum]
  exact Finset.sum_comm

lemma laplacianPoly_C_mul (d : ℕ) (r : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    laplacianPoly d (C r * P) = C r * laplacianPoly d P := by
  unfold laplacianPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_C_mul, pderiv_C_mul]

/-! ## Main general-`k` theorem -/

/-- Coefficient of `s^(k-2m-2) r^m` from the first Laplacian term. -/
noncomputable def coeffA (d k m : ℕ) : ℝ :=
  cD d k m * (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)

/-- Coefficient of `s^(k-2m) r^(m-1)` from the second Laplacian term. -/
noncomputable def coeffB (d k m : ℕ) : ℝ :=
  cD d k m * (2 * (m : ℝ) *
    (2 * ((k - 2 * m : ℕ) : ℝ) + 2 * (m : ℝ) + (d : ℝ) - 2))

/-- **General-`k` harmonicity in dimension `d ≥ 3`:** for every `k : ℕ`, every
`d ≥ 3` and every unit vector `u` in `ℝ^d`, the formal `d`-dimensional
Laplacian of `Zpoly d k u` vanishes identically. -/
theorem laplacianPoly_Zpoly (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (u : V d)
    (hu : (∑ i : Fin d, u i ^ 2) = 1) :
    laplacianPoly d (Zpoly d k u) = 0 := by
  set s := dotPoly u
  set r := normSqPoly d
  have hmain : laplacianPoly d (Zpoly d k u) =
      (∑ m ∈ Finset.range (k / 2 + 1), C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m)
      + (∑ m ∈ Finset.range (k / 2 + 1),
          C (coeffB d k m) * s ^ (k - 2 * m) * r ^ (m - 1)) := by
    unfold Zpoly
    rw [laplacianPoly_sum]
    have hterm : ∀ m ∈ Finset.range (k / 2 + 1),
        laplacianPoly d (C (cD d k m) * s ^ (k - 2 * m) * r ^ m)
        = C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m
          + C (coeffB d k m) * s ^ (k - 2 * m) * r ^ (m - 1) := by
      intro m hm
      have hmk : 2 * m ≤ k := by
        have hlt : m < k / 2 + 1 := Finset.mem_range.mp hm
        omega
      have hterm_eq : C (cD d k m) * s ^ (k - 2 * m) * r ^ m
          = C (cD d k m) * (s ^ (k - 2 * m) * r ^ m) := by ring
      rw [hterm_eq, laplacianPoly_C_mul, laplacianPoly_monomial u hu (k - 2 * m) m]
      rw [mul_add]
      have h1 : C (cD d k m) * (C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) *
            s ^ (k - 2 * m - 2) * r ^ m)
          = C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m := by
        unfold coeffA
        calc
          C (cD d k m) * (C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) *
                s ^ (k - 2 * m - 2) * r ^ m)
              = (C (cD d k m) * C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)) *
                  s ^ (k - 2 * m - 2) * r ^ m := by ring
          _ = C (cD d k m * (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)) *
                  s ^ (k - 2 * m - 2) * r ^ m := by rw [← map_mul]
      have h2 : C (cD d k m) * (C (2 * (m : ℝ) *
              (2 * ((k - 2 * m : ℕ) : ℝ) + 2 * (m : ℝ) + (d : ℝ) - 2)) *
            s ^ (k - 2 * m) * r ^ (m - 1))
          = C (coeffB d k m) * s ^ (k - 2 * m) * r ^ (m - 1) := by
        unfold coeffB
        calc
          C (cD d k m) * (C (2 * (m : ℝ) *
                  (2 * ((k - 2 * m : ℕ) : ℝ) + 2 * (m : ℝ) + (d : ℝ) - 2)) *
                s ^ (k - 2 * m) * r ^ (m - 1))
              = (C (cD d k m) *
                    C (2 * (m : ℝ) *
                      (2 * ((k - 2 * m : ℕ) : ℝ) + 2 * (m : ℝ) + (d : ℝ) - 2))) *
                  s ^ (k - 2 * m) * r ^ (m - 1) := by ring
          _ = C (cD d k m * (2 * (m : ℝ) *
                    (2 * ((k - 2 * m : ℕ) : ℝ) + 2 * (m : ℝ) + (d : ℝ) - 2))) *
                  s ^ (k - 2 * m) * r ^ (m - 1) := by rw [← map_mul]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib]
  have hcoeffA_last : coeffA d k (k / 2) = 0 := by
    unfold coeffA
    have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hlt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have h : k - 2 * (k / 2) = 0 ∨ k - 2 * (k / 2) = 1 := by omega
    rcases h with h | h
    · have hprod : ((k - 2 * (k / 2)) * (k - 2 * (k / 2) - 1) : ℕ) = 0 := by simp [h]
      simp [hprod]
    · have hprod : ((k - 2 * (k / 2)) * (k - 2 * (k / 2) - 1) : ℕ) = 0 := by simp [h]
      simp [hprod]
  have hcoeffB_zero : coeffB d k 0 = 0 := by
    unfold coeffB
    simp
  have hsum1 : (∑ m ∈ Finset.range (k / 2 + 1),
        C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m)
      = ∑ m ∈ Finset.range (k / 2),
        C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m := by
    rw [Finset.sum_range_succ]
    have hlast : C (coeffA d k (k / 2)) *
        s ^ (k - 2 * (k / 2) - 2) * r ^ (k / 2) = 0 := by
      rw [hcoeffA_last, map_zero, zero_mul, zero_mul]
    rw [hlast, add_zero]
  have hsum2 : (∑ m ∈ Finset.range (k / 2 + 1),
        C (coeffB d k m) * s ^ (k - 2 * m) * r ^ (m - 1))
      = ∑ m ∈ Finset.range (k / 2),
        C (coeffB d k (m + 1)) * s ^ (k - 2 * (m + 1)) * r ^ ((m + 1) - 1) := by
    rw [Finset.sum_range_succ']
    have hfirst : C (coeffB d k 0) * s ^ (k - 2 * 0) * r ^ (0 - 1) = 0 := by
      rw [hcoeffB_zero, map_zero, zero_mul, zero_mul]
    rw [hfirst, add_zero]
  rw [hmain, hsum1, hsum2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m hm
  have hmk : 2 * (m + 1) ≤ k := by
    have hlt : m < k / 2 := Finset.mem_range.mp hm
    omega
  have hsumzero : coeffA d k m + coeffB d k (m + 1) = 0 := by
    have hrec := cD_recurrence d k m hd hmk
    have hA : (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) =
        ((k - 2 * m : ℕ) : ℝ) * ((k - 2 * m - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hB : 2 * ((m + 1 : ℕ) : ℝ) *
          (2 * ((k - 2 * (m + 1) : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + (d : ℝ) - 2)
        = 2 * ((m + 1 : ℕ) : ℝ) * ((2 * k - 2 * m + d - 4 : ℕ) : ℝ) := by
      have hnat : 2 * (k - 2 * (m + 1)) + 2 * (m + 1) + d - 2 =
          2 * k - 2 * m + d - 4 := by omega
      have hle : 2 ≤ 2 * (k - 2 * (m + 1)) + 2 * (m + 1) + d := by omega
      have hnatR : 2 * ((k - 2 * (m + 1) : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) +
          (d : ℝ) - 2 =
          ((2 * (k - 2 * (m + 1)) + 2 * (m + 1) + d - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hR : ((2 * k - 2 * m + d - 4 : ℕ) : ℝ) =
          (2 * ((k - 2 * (m + 1) : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + (d : ℝ) - 2) := by
        rw [← hnat]
        exact hnatR.symm
      rw [hR]
    unfold coeffA coeffB
    rw [hA, hB]
    linear_combination hrec
  have hexp : k - 2 * (m + 1) = k - 2 * m - 2 := by omega
  have hmsucc : (m + 1) - 1 = m := by omega
  rw [hexp, hmsucc]
  have hfac : C (coeffA d k m) * s ^ (k - 2 * m - 2) * r ^ m
        + C (coeffB d k (m + 1)) * s ^ (k - 2 * m - 2) * r ^ m
      = (C (coeffA d k m) + C (coeffB d k (m + 1))) * s ^ (k - 2 * m - 2) * r ^ m := by
    ring
  rw [hfac, ← map_add, hsumzero, map_zero, zero_mul, zero_mul]

/-- Pointwise evaluation form: `(Δ Z_u^{(k,d)})(v) = 0` for all `v`. -/
theorem eval_laplacianPoly_Zpoly (d : ℕ) (hd : 3 ≤ d) (k : ℕ) (u : V d)
    (hu : (∑ i : Fin d, u i ^ 2) = 1) (v : V d) :
    MvPolynomial.eval v (laplacianPoly d (Zpoly d k u)) = 0 := by
  rw [laplacianPoly_Zpoly d hd k u hu]
  simp

/-! ## Explicit `d = 24` (`λ = 11`, Leech `Λ₂₄`) instantiation -/

/-- The `d = 24` Gegenbauer coefficient (`λ = 11`). -/
noncomputable def c24 (k m : ℕ) : ℝ := cD 24 k m

/-- The `d = 24` Gegenbauer parameter `λ = 11`. -/
lemma lambdaD_24 : lambdaD 24 = 11 := by norm_num [lambdaD]

/-- The `d = 24` zonal harmonic `Z_u^{(k,24)}(v)`. -/
noncomputable def Z24 (k : ℕ) (u v : V 24) : ℝ := Z 24 k u v

/-- The `d = 24` zonal polynomial in `ℝ[X_0,…,X_23]`. -/
noncomputable def Zpoly24 (k : ℕ) (u : V 24) : MvPolynomial (Fin 24) ℝ := Zpoly 24 k u

/-- The formal 24-dimensional Laplacian. -/
noncomputable def laplacianPoly24 (P : MvPolynomial (Fin 24) ℝ) :
    MvPolynomial (Fin 24) ℝ := laplacianPoly 24 P

/-- **Harmonicity in dimension 24:** for every `k : ℕ` and every unit vector
`u ∈ ℝ^24`, `laplacianPoly24 (Zpoly24 k u) = 0`. -/
theorem laplacianPoly_Zpoly24 (k : ℕ) (u : V 24)
    (hu : (∑ i : Fin 24, u i ^ 2) = 1) :
    laplacianPoly24 (Zpoly24 k u) = 0 :=
  laplacianPoly_Zpoly 24 (by norm_num) k u hu

/-- Pointwise form in dimension 24. -/
theorem eval_laplacianPoly_Zpoly24 (k : ℕ) (u : V 24)
    (hu : (∑ i : Fin 24, u i ^ 2) = 1) (v : V 24) :
    MvPolynomial.eval v (laplacianPoly24 (Zpoly24 k u)) = 0 := by
  rw [laplacianPoly_Zpoly24 k u hu]
  simp

/-- The degree-2 zonal Gegenbauer polynomial in dimension 24:
`P2_24 u v = 264 (u·v)^2 - 11 ‖v‖^2 = 11 (24 (u·v)^2 - ‖v‖^2)`. -/
noncomputable def P2_24 (u v : V 24) : ℝ :=
  264 * (dot u v) ^ 2 - 11 * normSq v

lemma c24_two_zero : c24 2 0 = 264 := by
  norm_num [c24, cD, lambdaD, rising]

lemma c24_two_one : c24 2 1 = -11 := by
  norm_num [c24, cD, lambdaD, rising]

lemma cD_24_2_0 : cD 24 2 0 = 264 := c24_two_zero

lemma cD_24_2_1 : cD 24 2 1 = -11 := c24_two_one

lemma P2_24_eq_Z24 (u v : V 24) : P2_24 u v = Z24 2 u v := by
  simp [P2_24, Z24, Z, cD_24_2_0, cD_24_2_1, Finset.sum_range_succ]
  ring

/-- The degree-2 `d = 24` zonal polynomial is harmonic. -/
theorem laplacianPoly_P2_24 (u : V 24)
    (hu : (∑ i : Fin 24, u i ^ 2) = 1) :
    laplacianPoly24 (C (264 : ℝ) * dotPoly u ^ 2 -
        11 * normSqPoly 24) = 0 := by
  have hZ : Zpoly24 2 u =
      C (264 : ℝ) * dotPoly u ^ 2 - 11 * normSqPoly 24 := by
    simp [Zpoly24, Zpoly, cD_24_2_0, cD_24_2_1, Finset.sum_range_succ]
    rw [show (11 : MvPolynomial (Fin 24) ℝ) = C (11 : ℝ) from (map_ofNat C 11).symm]
    ring
  rw [← hZ]
  exact laplacianPoly_Zpoly24 2 u hu


/-! ## Consistency with `E8HarmonicTower` at `d = 8` -/

lemma rising_three (n : ℕ) :
    rising (3 : ℝ) n = ((Nat.factorial (n + 2) : ℝ) / 2) := by
  induction n with
  | zero => norm_num [rising]
  | succ n ih =>
      rw [rising_succ, ih]
      have hfac : Nat.factorial (n + 1 + 2) = (n + 3) * Nat.factorial (n + 2) := by
        have h : n + 1 + 2 = (n + 2) + 1 := by omega
        conv_lhs => rw [h]
        rw [Nat.factorial_succ]
      rw [hfac]
      push_cast
      ring

/-- For `d = 8`, the general coefficient `cD 8 k m` is exactly
`BerggrenZeta.E8HarmonicTower.c k m`. -/
lemma cD_eight_eq_c (k m : ℕ) :
    cD 8 k m = BerggrenZeta.E8HarmonicTower.c k m := by
  have hlam : lambdaD 8 = 3 := by norm_num [lambdaD]
  unfold cD BerggrenZeta.E8HarmonicTower.c
  rw [hlam, rising_three]
  ring

end BerggrenZeta.Gegenbauer24DTower
