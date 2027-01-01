import Mathlib
import BerggrenZeta.E8HarmonicDelta

/-!
# General-`k` zonal harmonics on `ℝ^8` and the degree-12 E8 root-shell witness

For `v : Fin 8 → ℝ` write `dot u v = ∑ i, u i * v i` and
`normSq v = ∑ i, v i ^ 2`.  The degree-`k` zonal Gegenbauer coefficients are

  `c k m = (-1)^m * (k - m + 2)! / (2 * m! * (k - 2m)!) * 2^(k - 2m)`,

and the zonal polynomial is

  `Z k u v = ∑_{m=0}^{⌊k/2⌋} c k m * (dot u v)^(k - 2m) * (normSq v)^m`.

The main general-`k` theorem is `laplacianPoly_Zpoly`: the formal polynomial
`Zpoly k u : MvPolynomial (Fin 8) ℝ` has vanishing 8-dimensional formal
Laplacian `laplacianPoly P = ∑ i, ∂_i (∂_i P)` for every `k : ℕ` and every
unit `u` (`∑ i, u i ^ 2 = 1`).  The proof uses:

1. the exact coefficient recurrence `c_recurrence`
   `(k-2m)(k-2m-1) c_{k,m} + 4(m+1)(k-m+2) c_{k,m+1} = 0`
   (equivalently `c_recurrence_directive`, with `2(m+1)(2k-2m+4)`);
2. the exact formal Laplacian of a monomial `dotPoly u ^ a * normSqPoly ^ b`
   (`laplacianPoly_monomial`), namely
   `a(a-1) s^(a-2) r^b + 4 b (a + b + 3) s^a r^(b-1)`;
3. pairing the `m`-th `s`-term with the `(m+1)`-th `r`-term so that every
   coefficient is killed by (1).

For `k = 12` the explicit Gegenbauer polynomial `C12` is proved equal to the
same coefficient sum (`C12_eq_sum`), and on an abstract E8 root shell
(`BerggrenZeta.E8HarmonicDelta.E8RootShell`, carrying the exact inner-product
distribution `0:126, 1:56, -1:56, 2:1, -2:1`; grouped by `|inner product|`:
`0:126, 1:112, 2:2`) the zonal shell sum is the nonzero value `1053696`:
`shellSum12_eq`, `e8_shell_P12_ne_zero`.  Honest scope: the explicit
240-element E8 root set and its distribution are not constructed here; the
shell statements are conditional on `E8RootShell`.  Weighted theta modularity
and shell enumeration are outside this finite module.
-/

open MvPolynomial
open scoped BigOperators
open scoped RealInnerProductSpace
open scoped InnerProductSpace

namespace BerggrenZeta.E8HarmonicTower

/-- Coordinate vectors in `ℝ^8`. -/
abbrev V := Fin 8 → ℝ

/-! ## Dot product, norm squared, and Gegenbauer coefficients -/

/-- The standard dot product on `Fin 8 → ℝ`. -/
noncomputable def dot (u v : V) : ℝ := ∑ i : Fin 8, u i * v i

/-- The squared Euclidean norm on `Fin 8 → ℝ`. -/
noncomputable def normSq (v : V) : ℝ := ∑ i : Fin 8, v i ^ 2

/-- The Gegenbauer coefficient
`c_{k,m} = (-1)^m (k-m+2)! / (2 m! (k-2m)!) 2^{k-2m}`. -/
noncomputable def c (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    (((Nat.factorial (k - m + 2) : ℝ) /
      (2 * (Nat.factorial m : ℝ) * (Nat.factorial (k - 2 * m) : ℝ))) *
      (2 : ℝ) ^ (k - 2 * m))

/-- Exact coefficient recurrence for `c`, needed for `2(m+1) ≤ k`:
`(k-2m)(k-2m-1) c_{k,m} + 4(m+1)(k-m+2) c_{k,m+1} = 0`. -/
lemma c_recurrence (k m : ℕ) (hm : 2 * (m + 1) ≤ k) :
    ((k - 2 * m : ℕ) : ℝ) * ((k - 2 * m - 1 : ℕ) : ℝ) * c k m
      + 4 * ((m + 1 : ℕ) : ℝ) * ((k - m + 2 : ℕ) : ℝ) * c k (m + 1) = 0 := by
  have h2 : k - 2 * (m + 1) = k - 2 * m - 2 := by omega
  have htop2 : k - (m + 1) + 2 = k - m + 1 := by omega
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
  have hfacTop : Nat.factorial (k - m + 2) =
      (k - m + 2) * Nat.factorial (k - m + 1) := by
    have h : k - m + 2 = (k - m + 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.factorial_succ, ← h]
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
  unfold c
  rw [h2, hfacA, hfacTop, hfacM, htop2, pow_succ, hpow]
  field_simp [hProdA_ne]
  push_cast
  ring

/-- The recurrence in the literal form quoted in the Round-29 directive:
`(k-2m)(k-2m-1) c_{k,m} + 2(m+1)(2k-2m+4) c_{k,m+1} = 0`. -/
lemma c_recurrence_directive (k m : ℕ) (hm : 2 * (m + 1) ≤ k) :
    ((k - 2 * m : ℕ) : ℝ) * ((k - 2 * m - 1 : ℕ) : ℝ) * c k m
      + 2 * ((m + 1 : ℕ) : ℝ) * ((2 * k - 2 * m + 4 : ℕ) : ℝ) * c k (m + 1) = 0 := by
  have hrec := c_recurrence k m hm
  have hcoef : 2 * ((m + 1 : ℕ) : ℝ) * ((2 * k - 2 * m + 4 : ℕ) : ℝ)
      = 4 * ((m + 1 : ℕ) : ℝ) * ((k - m + 2 : ℕ) : ℝ) := by
    have hnat : 2 * k - 2 * m + 4 = 2 * (k - m + 2) := by omega
    rw [hnat]
    push_cast
    ring
  rwa [hcoef]

/-! ## The zonal polynomial as a function and as an `MvPolynomial` -/

/-- The zonal polynomial `Z_u^{(k)}(v)`:
`∑_{m=0}^{⌊k/2⌋} c_{k,m} (u·v)^{k-2m} ‖v‖^{2m}`. -/
noncomputable def Z (k : ℕ) (u v : V) : ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), c k m * (dot u v) ^ (k - 2 * m) * (normSq v) ^ m

/-- The linear form `u · X = ∑ i, u_i X_i` in `ℝ[X_0,…,X_7]`. -/
noncomputable def dotPoly (u : V) : MvPolynomial (Fin 8) ℝ :=
  ∑ i : Fin 8, C (u i) * X i

/-- The quadratic form `‖X‖^2 = ∑ i, X_i^2` in `ℝ[X_0,…,X_7]`. -/
noncomputable def normSqPoly : MvPolynomial (Fin 8) ℝ :=
  ∑ i : Fin 8, X i ^ 2

/-- The polynomial `Z_u^{(k)} ∈ ℝ[X_0,…,X_7]`. -/
noncomputable def Zpoly (k : ℕ) (u : V) : MvPolynomial (Fin 8) ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), C (c k m) * dotPoly u ^ (k - 2 * m) * normSqPoly ^ m

/-- Evaluating `Zpoly k u` at `v` gives the zonal polynomial `Z k u v`. -/
lemma eval_Zpoly (k : ℕ) (u v : V) :
    MvPolynomial.eval v (Zpoly k u) = Z k u v := by
  simp [Zpoly, Z, dotPoly, normSqPoly, dot, normSq]

/-- The formal 8-dimensional Laplacian on `ℝ[X_0,…,X_7]`. -/
noncomputable def laplacianPoly (P : MvPolynomial (Fin 8) ℝ) : MvPolynomial (Fin 8) ℝ :=
  ∑ i : Fin 8, pderiv i (pderiv i P)

/- ## Formal partial derivatives of the building blocks -/

lemma pderiv_dotPoly (u : V) (i : Fin 8) : pderiv i (dotPoly u) = C (u i) := by
  unfold dotPoly
  rw [map_sum]
  simp only [pderiv_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pderiv_normSqPoly (i : Fin 8) :
    pderiv i normSqPoly = (2 : MvPolynomial (Fin 8) ℝ) * X i := by
  unfold normSqPoly
  rw [map_sum]
  simp only [pderiv_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma pderiv_dotPoly_pow (u : V) (i : Fin 8) (a : ℕ) :
    pderiv i (dotPoly u ^ a) = C (a : ℝ) * dotPoly u ^ (a - 1) * C (u i) := by
  rw [pderiv_pow, pderiv_dotPoly]
  simp only [map_natCast, mul_assoc]

lemma pderiv_normSqPoly_pow (i : Fin 8) (b : ℕ) :
    pderiv i (normSqPoly ^ b) = C (2 * (b : ℝ)) * X i * normSqPoly ^ (b - 1) := by
  rw [pderiv_pow, pderiv_normSqPoly]
  have hb : (b : MvPolynomial (Fin 8) ℝ) = C (b : ℝ) := (map_natCast C b).symm
  have h2 : (2 : MvPolynomial (Fin 8) ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
  rw [hb, h2]
  have hm : (C (b : ℝ) : MvPolynomial (Fin 8) ℝ) * C (2 : ℝ) = C (2 * (b : ℝ)) := by
    rw [← map_mul]
    ring_nf
  calc
    C (b : ℝ) * normSqPoly ^ (b - 1) * (C (2 : ℝ) * X i)
        = (C (b : ℝ) * C (2 : ℝ)) * X i * normSqPoly ^ (b - 1) := by ring
    _ = C (2 * (b : ℝ)) * X i * normSqPoly ^ (b - 1) := by rw [hm]

lemma pderiv_pderiv_dotPoly_pow (u : V) (i : Fin 8) (a : ℕ) :
    pderiv i (pderiv i (dotPoly u ^ a)) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) * dotPoly u ^ (a - 2) := by
  rw [pderiv_dotPoly_pow, mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_C, mul_zero, add_zero,
    pderiv_dotPoly_pow]
  have hexp : a - 1 - 1 = a - 2 := by omega
  rw [hexp]
  have hc : (C (a : ℝ) : MvPolynomial (Fin 8) ℝ) * C ((a - 1 : ℕ) : ℝ) *
        C (u i) * C (u i) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) := by
    rw [← map_mul, ← map_mul, ← map_mul, map_pow, sq, ← map_mul, ← map_mul]
    congr 1
    push_cast
    ring
  rw [← hc]
  ring

lemma pderiv_pderiv_normSqPoly_pow (i : Fin 8) (b : ℕ) :
    pderiv i (pderiv i (normSqPoly ^ b)) =
      C (2 * (b : ℝ)) * normSqPoly ^ (b - 1)
      + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * X i ^ 2 * normSqPoly ^ (b - 2) := by
  rw [pderiv_normSqPoly_pow]
  have h : C (2 * (b : ℝ)) * X i * normSqPoly ^ (b - 1)
      = C (2 * (b : ℝ)) * (X i * normSqPoly ^ (b - 1)) := by ring
  rw [h, pderiv_C_mul, pderiv_mul, pderiv_X_self, one_mul, pderiv_normSqPoly_pow]
  have hexp : (b - 1) - 1 = b - 2 := by omega
  rw [hexp]
  have hc : (C (2 * (b : ℝ)) : MvPolynomial (Fin 8) ℝ) * C (2 * ((b - 1 : ℕ) : ℝ)) =
      C (((4 * (b * (b - 1)) : ℕ) : ℝ)) := by
    rw [← map_mul]
    congr 1
    push_cast
    ring
  calc
    C (2 * (b : ℝ)) * (normSqPoly ^ (b - 1)
        + X i * (C (2 * ((b - 1 : ℕ) : ℝ)) * X i * normSqPoly ^ (b - 2)))
      = C (2 * (b : ℝ)) * normSqPoly ^ (b - 1)
        + (C (2 * (b : ℝ)) * C (2 * ((b - 1 : ℕ) : ℝ))) * X i ^ 2 *
          normSqPoly ^ (b - 2) := by ring
    _ = C (2 * (b : ℝ)) * normSqPoly ^ (b - 1)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * X i ^ 2 * normSqPoly ^ (b - 2) := by rw [hc]

/-- Exact formal second partial derivative of `dotPoly u ^ a * normSqPoly ^ b`. -/
lemma pderiv_pderiv_monomial (u : V) (i : Fin 8) (a b : ℕ) :
    pderiv i (pderiv i (dotPoly u ^ a * normSqPoly ^ b)) =
      C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) * dotPoly u ^ (a - 2) * normSqPoly ^ b
      + C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) * dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1) * X i
      + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 2) * X i ^ 2
      + C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]
  rw [pderiv_pderiv_dotPoly_pow, pderiv_pderiv_normSqPoly_pow, pderiv_dotPoly_pow,
    pderiv_normSqPoly_pow]
  rw [map_pow]
  have hmid : C (((4 * (a * b) : ℕ) : ℝ)) =
      (C (a : ℝ) : MvPolynomial (Fin 8) ℝ) * C (2 * (b : ℝ))
      + C (a : ℝ) * C (2 * (b : ℝ)) := by
    rw [← map_mul, ← map_add]
    congr 1
    push_cast
    ring
  rw [hmid]
  ring

/-! ## The formal Laplacian of a monomial -/

lemma sum_C_sq (u : V) (hu : (∑ i : Fin 8, u i ^ 2) = 1) :
    (∑ i : Fin 8, C ((u i) ^ 2)) = (1 : MvPolynomial (Fin 8) ℝ) := by
  rw [← map_sum, hu]
  simp

/-- For a unit vector `u`, the formal Laplacian of
`dotPoly u ^ a * normSqPoly ^ b` is the explicit polynomial
`a(a-1) s^(a-2) r^b + 4 b (a+b+3) s^a r^(b-1)`. -/
lemma laplacianPoly_monomial (u : V) (hu : (∑ i : Fin 8, u i ^ 2) = 1) (a b : ℕ) :
    laplacianPoly (dotPoly u ^ a * normSqPoly ^ b) =
      C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b
      + C (4 * (b : ℝ) * ((a : ℝ) + (b : ℝ) + 3)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
  unfold laplacianPoly
  rw [Finset.sum_congr rfl (fun i _ => pderiv_pderiv_monomial u i a b)]
  simp only [Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin 8, C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) *
        dotPoly u ^ (a - 2) * normSqPoly ^ b)
      = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b := by
    have hfactor : (∑ i : Fin 8, C (((a * (a - 1) : ℕ) : ℝ)) * C ((u i) ^ 2) *
          dotPoly u ^ (a - 2) * normSqPoly ^ b)
        = (C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b) *
            (∑ i : Fin 8, C ((u i) ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor, sum_C_sq u hu, mul_one]
  have hs2 : (∑ i : Fin 8, C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) *
        dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1) * X i)
      = C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
    have hfactor : (∑ i : Fin 8, C (((4 * (a * b) : ℕ) : ℝ)) * C (u i) *
          dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1) * X i)
        = (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1)) *
            (∑ i : Fin 8, C (u i) * X i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor]
    change (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1)) *
        dotPoly u = C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)
    by_cases ha : a = 0
    · subst ha
      simp
    · have hexp : a - 1 + 1 = a := by omega
      calc
        (C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ (a - 1) * normSqPoly ^ (b - 1)) *
            dotPoly u
            = C (((4 * (a * b) : ℕ) : ℝ)) *
                (dotPoly u ^ (a - 1) * dotPoly u) * normSqPoly ^ (b - 1) := by ring
        _ = C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
            rw [← pow_succ, hexp]
  have hs3 : (∑ i : Fin 8, C (((4 * (b * (b - 1)) : ℕ) : ℝ)) *
        dotPoly u ^ a * normSqPoly ^ (b - 2) * X i ^ 2)
      = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
    have hfactor : (∑ i : Fin 8, C (((4 * (b * (b - 1)) : ℕ) : ℝ)) *
          dotPoly u ^ a * normSqPoly ^ (b - 2) * X i ^ 2)
        = (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 2)) *
            (∑ i : Fin 8, X i ^ 2) := by
      rw [Finset.mul_sum]
    rw [hfactor]
    change (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 2)) *
        normSqPoly = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)
    by_cases hb : b < 2
    · interval_cases b <;> simp
    · have hb2 : 2 ≤ b := by omega
      have hexp : b - 2 + 1 = b - 1 := by omega
      calc
        (C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 2)) *
            normSqPoly
            = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a *
                (normSqPoly ^ (b - 2) * normSqPoly) := by ring
        _ = C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
            rw [← pow_succ, hexp]
  have hs4 : (∑ i : Fin 8, C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1))
      = C (16 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
    have hfactor : (∑ i : Fin 8, C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1))
        = (C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)) *
            (∑ _i : Fin 8, (1 : MvPolynomial (Fin 8) ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor]
    have h8 : (∑ _i : Fin 8, (1 : MvPolynomial (Fin 8) ℝ)) = 8 := by simp
    rw [h8]
    have hc : C (2 * (b : ℝ)) * (8 : MvPolynomial (Fin 8) ℝ) = C (16 * (b : ℝ)) := by
      rw [show (8 : MvPolynomial (Fin 8) ℝ) = C (8 : ℝ) from (map_ofNat C 8).symm,
        ← map_mul]
      congr 1
      ring
    calc
      (C (2 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)) * 8
          = (C (2 * (b : ℝ)) * 8) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by ring
      _ = C (16 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by rw [hc]
  rw [hs1, hs2, hs3, hs4]
  have hcombine : (C (((4 * (a * b) : ℕ) : ℝ)) : MvPolynomial (Fin 8) ℝ)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) + C (16 * (b : ℝ))
      = C (4 * (b : ℝ) * ((a : ℝ) + (b : ℝ) + 3)) := by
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
    C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b
        + C (((4 * (a * b) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)
        + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)
        + C (16 * (b : ℝ)) * dotPoly u ^ a * normSqPoly ^ (b - 1)
      = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b
        + (C (((4 * (a * b) : ℕ) : ℝ)) + C (((4 * (b * (b - 1)) : ℕ) : ℝ)) + C (16 * (b : ℝ))) *
            dotPoly u ^ a * normSqPoly ^ (b - 1) := by ring
    _ = C (((a * (a - 1) : ℕ) : ℝ)) * dotPoly u ^ (a - 2) * normSqPoly ^ b
        + C (4 * (b : ℝ) * ((a : ℝ) + (b : ℝ) + 3)) * dotPoly u ^ a * normSqPoly ^ (b - 1) := by
          rw [hcombine]

/-! ## Linearity of the formal Laplacian -/

lemma laplacianPoly_sum (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 8) ℝ) :
    laplacianPoly (∑ i ∈ s, f i) = ∑ i ∈ s, laplacianPoly (f i) := by
  unfold laplacianPoly
  simp_rw [map_sum]
  exact Finset.sum_comm

lemma laplacianPoly_C_mul (r : ℝ) (P : MvPolynomial (Fin 8) ℝ) :
    laplacianPoly (C r * P) = C r * laplacianPoly P := by
  unfold laplacianPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_C_mul, pderiv_C_mul]

/-! ## Main general-`k` theorem -/

/-- Coefficient of `s^(k-2m-2) r^m` from the first Laplacian term. -/
noncomputable def coeffA (k m : ℕ) : ℝ :=
  c k m * (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)

/-- Coefficient of `s^(k-2m) r^(m-1)` from the second Laplacian term. -/
noncomputable def coeffB (k m : ℕ) : ℝ :=
  c k m * (4 * (m : ℝ) * (((k - 2 * m : ℕ) : ℝ) + (m : ℝ) + 3))

/-- **General-`k` harmonicity:** for every `k : ℕ` and every unit vector
`u` in `ℝ^8`, the formal 8-dimensional Laplacian of the degree-`k` zonal
polynomial `Zpoly k u` vanishes identically. -/
theorem laplacianPoly_Zpoly (k : ℕ) (u : V) (hu : (∑ i : Fin 8, u i ^ 2) = 1) :
    laplacianPoly (Zpoly k u) = 0 := by
  set s := dotPoly u
  set r := normSqPoly
  have hmain : laplacianPoly (Zpoly k u) =
      (∑ m ∈ Finset.range (k / 2 + 1), C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m)
      + (∑ m ∈ Finset.range (k / 2 + 1), C (coeffB k m) * s ^ (k - 2 * m) * r ^ (m - 1)) := by
    unfold Zpoly
    rw [laplacianPoly_sum]
    have hterm : ∀ m ∈ Finset.range (k / 2 + 1),
        laplacianPoly (C (c k m) * s ^ (k - 2 * m) * r ^ m)
        = C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m
          + C (coeffB k m) * s ^ (k - 2 * m) * r ^ (m - 1) := by
      intro m hm
      have hmk : 2 * m ≤ k := by
        have hlt : m < k / 2 + 1 := Finset.mem_range.mp hm
        omega
      have hterm_eq : C (c k m) * s ^ (k - 2 * m) * r ^ m
          = C (c k m) * (s ^ (k - 2 * m) * r ^ m) := by ring
      rw [hterm_eq, laplacianPoly_C_mul, laplacianPoly_monomial u hu (k - 2 * m) m]
      rw [mul_add]
      have h1 : C (c k m) * (C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) *
            s ^ (k - 2 * m - 2) * r ^ m)
          = C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m := by
        unfold coeffA
        calc
          C (c k m) * (C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) *
                s ^ (k - 2 * m - 2) * r ^ m)
              = (C (c k m) * C (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)) *
                  s ^ (k - 2 * m - 2) * r ^ m := by ring
          _ = C (c k m * (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ)) *
                  s ^ (k - 2 * m - 2) * r ^ m := by rw [← map_mul]
      have h2 : C (c k m) * (C (4 * (m : ℝ) * (((k - 2 * m : ℕ) : ℝ) + (m : ℝ) + 3)) *
            s ^ (k - 2 * m) * r ^ (m - 1))
          = C (coeffB k m) * s ^ (k - 2 * m) * r ^ (m - 1) := by
        unfold coeffB
        calc
          C (c k m) * (C (4 * (m : ℝ) * (((k - 2 * m : ℕ) : ℝ) + (m : ℝ) + 3)) *
                s ^ (k - 2 * m) * r ^ (m - 1))
              = (C (c k m) *
                  C (4 * (m : ℝ) * (((k - 2 * m : ℕ) : ℝ) + (m : ℝ) + 3))) *
                  s ^ (k - 2 * m) * r ^ (m - 1) := by ring
          _ = C (c k m *
                  (4 * (m : ℝ) * (((k - 2 * m : ℕ) : ℝ) + (m : ℝ) + 3))) *
                  s ^ (k - 2 * m) * r ^ (m - 1) := by rw [← map_mul]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib]
  have hcoeffA_last : coeffA k (k / 2) = 0 := by
    unfold coeffA
    have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hlt : k % 2 < 2 := Nat.mod_lt k (by norm_num)
    have h : k - 2 * (k / 2) = 0 ∨ k - 2 * (k / 2) = 1 := by omega
    rcases h with h | h
    · have hprod : ((k - 2 * (k / 2)) * (k - 2 * (k / 2) - 1) : ℕ) = 0 := by simp [h]
      simp [hprod]
    · have hprod : ((k - 2 * (k / 2)) * (k - 2 * (k / 2) - 1) : ℕ) = 0 := by simp [h]
      simp [hprod]
  have hcoeffB_zero : coeffB k 0 = 0 := by
    unfold coeffB
    simp
  have hsum1 : (∑ m ∈ Finset.range (k / 2 + 1),
        C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m)
      = ∑ m ∈ Finset.range (k / 2),
        C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m := by
    rw [Finset.sum_range_succ]
    have hlast : C (coeffA k (k / 2)) * s ^ (k - 2 * (k / 2) - 2) * r ^ (k / 2) = 0 := by
      rw [hcoeffA_last, map_zero, zero_mul, zero_mul]
    rw [hlast, add_zero]
  have hsum2 : (∑ m ∈ Finset.range (k / 2 + 1),
        C (coeffB k m) * s ^ (k - 2 * m) * r ^ (m - 1))
      = ∑ m ∈ Finset.range (k / 2),
        C (coeffB k (m + 1)) * s ^ (k - 2 * (m + 1)) * r ^ ((m + 1) - 1) := by
    rw [Finset.sum_range_succ']
    have hfirst : C (coeffB k 0) * s ^ (k - 2 * 0) * r ^ (0 - 1) = 0 := by
      rw [hcoeffB_zero, map_zero, zero_mul, zero_mul]
    rw [hfirst, add_zero]
  rw [hmain, hsum1, hsum2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m hm
  have hmk : 2 * (m + 1) ≤ k := by
    have hlt : m < k / 2 := Finset.mem_range.mp hm
    omega
  have hsumzero : coeffA k m + coeffB k (m + 1) = 0 := by
    have hrec := c_recurrence k m hmk
    have hA : (((k - 2 * m) * (k - 2 * m - 1) : ℕ) : ℝ) =
        ((k - 2 * m : ℕ) : ℝ) * ((k - 2 * m - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have hB : 4 * ((m + 1 : ℕ) : ℝ) *
          (((k - 2 * (m + 1) : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + 3)
        = 4 * ((m + 1 : ℕ) : ℝ) * ((k - m + 2 : ℕ) : ℝ) := by
      have hnat : k - m + 2 = (k - 2 * (m + 1)) + (m + 1) + 3 := by omega
      have hR : ((k - m + 2 : ℕ) : ℝ) =
          (((k - 2 * (m + 1) : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + 3) := by
        rw [hnat]
        push_cast
        ring
      rw [hR]
    unfold coeffA coeffB
    rw [hA, hB]
    linear_combination hrec
  have hexp : k - 2 * (m + 1) = k - 2 * m - 2 := by omega
  have hmsucc : (m + 1) - 1 = m := by omega
  rw [hexp, hmsucc]
  have hfac : C (coeffA k m) * s ^ (k - 2 * m - 2) * r ^ m
        + C (coeffB k (m + 1)) * s ^ (k - 2 * m - 2) * r ^ m
      = (C (coeffA k m) + C (coeffB k (m + 1))) * s ^ (k - 2 * m - 2) * r ^ m := by ring
  rw [hfac, ← map_add, hsumzero, map_zero, zero_mul, zero_mul]

/-- Pointwise evaluation form of the general-`k` theorem:
`(Δ Z_u^{(k)})(v) = 0` for all `v`. -/
theorem eval_laplacianPoly_Zpoly (k : ℕ) (u : V)
    (hu : (∑ i : Fin 8, u i ^ 2) = 1) (v : V) :
    MvPolynomial.eval v (laplacianPoly (Zpoly k u)) = 0 := by
  rw [laplacianPoly_Zpoly k u hu]
  simp

/-! ## Concrete witness `k = 12`: `C12^{(3)}` and the E8 root shell -/

/-- The degree-12 Gegenbauer polynomial `C_{12}^{(3)}`. -/
noncomputable def C12 (t : ℝ) : ℝ :=
  372736 * t ^ 12 - 878592 * t ^ 10 + 760320 * t ^ 8 - 295680 * t ^ 6
    + 50400 * t ^ 4 - 3024 * t ^ 2 + 28

/-- The explicit degree-12 polynomial is exactly the coefficient sum from `c`. -/
lemma C12_eq_sum (t : ℝ) :
    C12 t = ∑ m ∈ Finset.range 7, c 12 m * t ^ (12 - 2 * m) := by
  simp [C12, c, Finset.sum_range_succ]
  ring

lemma C12_zero : C12 0 = 28 := by norm_num [C12]
lemma C12_half : C12 (1 / 2) = 5 := by norm_num [C12]
lemma C12_one : C12 1 = 6188 := by norm_num [C12]

/-- The zonal value at a root `v` (`‖v‖^2 = 2`) is `2^6 C12(1) = 396032`. -/
lemma P12_root_value : (2 : ℝ) ^ 6 * C12 1 = 396032 := by
  rw [C12_one]
  norm_num

/-- The `k = 12` zonal shell sum over a finite root set `R` with the E8
inner-product distribution, in the normalized Gegenbauer form
`∑ r, ‖v‖^12 C12^{(3)}((r·v)/(√2 ‖v‖))` (here `‖v‖^2 = 2`). -/
noncomputable def shellSum12 (R : Finset (EuclideanSpace ℝ (Fin 8)))
    (v : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ r ∈ R, (‖v‖ ^ 2) ^ 6 * C12 (⟪r, v⟫_ℝ / 2)

/-- The exact E8 distribution used: values `0, 1, -1, 2, -2` have
multiplicities `126, 56, 56, 1, 1`; grouped by the inner product value
`0` (126), `±1` (112) and `±2` (2). -/
lemma E8RootShell_grouped_counts {R : Finset (EuclideanSpace ℝ (Fin 8))}
    {v : EuclideanSpace ℝ (Fin 8)} (h : E8HarmonicDelta.E8RootShell R v) :
    (E8HarmonicDelta.fiber R v 0).card = 126 ∧
    (E8HarmonicDelta.fiber R v 1).card + (E8HarmonicDelta.fiber R v (-1)).card = 112 ∧
    (E8HarmonicDelta.fiber R v 2).card + (E8HarmonicDelta.fiber R v (-2)).card = 2 := by
  refine ⟨h.count_zero, ?_, ?_⟩
  · rw [h.count_one, h.count_neg_one]
  · rw [h.count_two, h.count_neg_two]

/-- On an E8 root shell (`R` of 240 roots, `‖v‖^2 = 2`), the `k = 12` zonal
shell sum equals `2^6 (126·C12(0) + 112·C12(1/2) + 2·C12(1)) = 1053696`. -/
theorem shellSum12_eq {R : Finset (EuclideanSpace ℝ (Fin 8))}
    {v : EuclideanSpace ℝ (Fin 8)} (h : E8HarmonicDelta.E8RootShell R v) :
    shellSum12 R v = 1053696 := by
  unfold shellSum12
  rw [← Finset.mul_sum]
  rw [E8HarmonicDelta.shell_sum_of_E8RootShell h (fun x : ℝ => C12 (x / 2))]
  rw [h.base_norm_sq]
  norm_num [C12]

/-- The degree-12 zonal shell sum on the E8 root shell is nonzero. -/
theorem e8_shell_P12_ne_zero {R : Finset (EuclideanSpace ℝ (Fin 8))}
    {v : EuclideanSpace ℝ (Fin 8)} (h : E8HarmonicDelta.E8RootShell R v) :
    shellSum12 R v ≠ 0 := by
  rw [shellSum12_eq h]
  norm_num

end BerggrenZeta.E8HarmonicTower
