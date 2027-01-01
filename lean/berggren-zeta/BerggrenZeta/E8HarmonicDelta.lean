import Mathlib

/-!
# Degree-8 E8 zonal8 harmonic and root-shell evaluation

For `E = ℝ^8` (as `EuclideanSpace ℝ (Fin 8)`), the degree-8 Gegenbauer
(zonal8 spherical) polynomial for dimension `d = 8` is

  `C8(t) = 11520 t^8 - 16128 t^6 + 6720 t^4 - 840 t^2 + 15`.

(The formula `1/2 (3003 t^8 - 5460 t^6 + 3150 t^4 - 588 t^2 + 21)`
circulating in some Round-28 drafts is not `C_8^{(3)}` and fails the
degree-8 Laplacian/harmonicity identity; it is not used here.)

This file formalizes two genuine finite / differential statements:

1. `zonal8_harmonic`: for a unit vector `u` (in fact `‖u‖ ^ 2 = 1` is what is
   used), the homogeneous degree-8 zonal8 function
   `zonal8 u v = ‖v‖^8 * C8 (⟪u,v⟫ / ‖v‖)`, written without division as
   `G ⟪u,v⟫ (‖v‖^2)`, has `Laplacian.laplacian (zonal8 u) = 0`.  The proof uses
   the actual Mathlib Fréchet Laplacian on `EuclideanSpace ℝ (Fin 8)` and the
   explicit two-variable polynomial identity
   `G_ss + 4 s G_sr + 4 r G_rr + 16 G_r = 0`.
2. `e8_root_shell_P8_ne_zero` and `P8RootSum_eq_144`: for a finite set `R` of
   240 roots of norm squared 2 whose inner products with a fixed root `v`
   (also norm squared 2) have the E8 root-shell distribution
   `(126, 56, 56, 1, 1)` at values `(0, 1, -1, 2, -2)`, the root-power-sum
   `P8(v) = sum_{r in R} (r·v)^8 - 30 (v·v)^4` evaluates to `144` (hence is
   nonzero).  The same multiplicity input gives the zonal8 shell sum
   `sum_{r in R} ‖v‖^8 C8((r·v)/2) = 103680 = 720 * 144`.

Honest scope: the explicit 240-element E8 root set, its cardinality and its
inner-product distribution are not constructed here; the shell theorems are
conditional on `E8RootShell R v`.  The identification of the root-power-sum
with the power-sum invariant `45/2 p2^4 - ... + 20160 e8`, weighted theta
series modularity, shell enumeration and the `34560 Δ` identity remain
outside this finite module.
-/

open scoped RealInnerProductSpace
open InnerProductSpace

namespace BerggrenZeta.E8HarmonicDelta

abbrev E := EuclideanSpace ℝ (Fin 8)

noncomputable def G (s r : ℝ) : ℝ :=
  11520*s^8 - 16128*s^6*r + 6720*s^4*r^2 - 840*s^2*r^3 + 15*r^4

noncomputable def Gs (s r : ℝ) : ℝ :=
  92160*s^7 - 96768*s^5*r + 26880*s^3*r^2 - 1680*s*r^3

noncomputable def Gr (s r : ℝ) : ℝ :=
  -16128*s^6 + 13440*s^4*r - 2520*s^2*r^2 + 60*r^3

noncomputable def Gss (s r : ℝ) : ℝ :=
  645120*s^6 - 483840*s^4*r + 80640*s^2*r^2 - 1680*r^3

noncomputable def Gsr (s r : ℝ) : ℝ :=
  -96768*s^5 + 53760*s^3*r - 5040*s*r^2

noncomputable def Grr (s r : ℝ) : ℝ :=
  13440*s^4 - 5040*s^2*r + 180*r^2

noncomputable def dG (s r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Gs s r • ContinuousLinearMap.fst ℝ ℝ ℝ + Gr s r • ContinuousLinearMap.snd ℝ ℝ ℝ

noncomputable def dGs (s r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Gss s r • ContinuousLinearMap.fst ℝ ℝ ℝ + Gsr s r • ContinuousLinearMap.snd ℝ ℝ ℝ

noncomputable def dGr (s r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  Gsr s r • ContinuousLinearMap.fst ℝ ℝ ℝ + Grr s r • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma hasFDerivAt_G2 (s r : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2) (dG s r) (s,r) := by
  unfold dG Gs Gr
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_snd
  have ht1 := (h1.pow 8).const_mul (11520 : ℝ)
  have ht2 := ((h1.pow 6).const_mul (16128 : ℝ)).mul h2
  have ht3 := ((h1.pow 4).const_mul (6720 : ℝ)).mul (h2.pow 2)
  have ht4 := ((h1.pow 2).const_mul (840 : ℝ)).mul (h2.pow 3)
  have ht5 := (h2.pow 4).const_mul (15 : ℝ)
  have h := ((ht1.sub ht2).add ht3).sub ht4 |>.add ht5
  change HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2) _ (s,r) at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

lemma hasFDerivAt_Gs2 (s r : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => Gs p.1 p.2) (dGs s r) (s,r) := by
  unfold dGs Gss Gsr
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_snd
  have ht1 := (h1.pow 7).const_mul (92160 : ℝ)
  have ht2 := ((h1.pow 5).const_mul (96768 : ℝ)).mul h2
  have ht3 := ((h1.pow 3).const_mul (26880 : ℝ)).mul (h2.pow 2)
  have ht4 := (h1.const_mul (1680 : ℝ)).mul (h2.pow 3)
  have h := ((ht1.sub ht2).add ht3).sub ht4
  change HasFDerivAt (fun p : ℝ × ℝ => Gs p.1 p.2) _ (s,r) at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

lemma hasFDerivAt_Gr2 (s r : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => Gr p.1 p.2) (dGr s r) (s,r) := by
  unfold dGr Gsr Grr
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,r) :=
    hasFDerivAt_snd
  have ht1 := (h1.pow 6).const_mul (-16128 : ℝ)
  have ht2 := ((h1.pow 4).const_mul (13440 : ℝ)).mul h2
  have ht3 := ((h1.pow 2).const_mul (2520 : ℝ)).mul (h2.pow 2)
  have ht4 := (h2.pow 3).const_mul (60 : ℝ)
  have h := ((ht1.add ht2).sub ht3).add ht4
  change HasFDerivAt (fun p : ℝ × ℝ => Gr p.1 p.2) _ (s,r) at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

noncomputable def s (u x : E) : ℝ := ⟪u, x⟫_ℝ
noncomputable def r (x : E) : ℝ := ‖x‖ ^ 2
noncomputable def zonal8 (u x : E) : ℝ := G (s u x) (r x)

lemma hasFDerivAt_s (u v : E) : HasFDerivAt (s u) (innerSL ℝ u) v := by
  simpa [s, innerSL_apply_apply] using (innerSL ℝ u).hasFDerivAt

lemma hasFDerivAt_r (v : E) : HasFDerivAt r (2 • innerSL ℝ v) v := by
  simpa [r] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt

lemma hasFDerivAt_zonal8 (u v : E) :
    HasFDerivAt (zonal8 u)
      (Gs (s u v) (r v) • innerSL ℝ u +
        (2 * Gr (s u v) (r v)) • innerSL ℝ v) v := by
  have hpair : HasFDerivAt (fun x : E => (s u x, r x))
      ((innerSL ℝ u).prod (2 • innerSL ℝ v)) v := by
    exact (hasFDerivAt_s u v).prodMk (hasFDerivAt_r v)
  have hcomp := (hasFDerivAt_G2 (s u v) (r v)).comp v hpair
  convert hcomp using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [dG, s, r]
  ring



noncomputable def A (u x : E) : ℝ := Gs (s u x) (r x)
noncomputable def B (u x : E) : ℝ := 2 * Gr (s u x) (r x)

noncomputable def dAfun (u v : E) : E →L[ℝ] ℝ :=
  Gss (s u v) (r v) • innerSL ℝ u + (2 * Gsr (s u v) (r v)) • innerSL ℝ v

noncomputable def dBfun (u v : E) : E →L[ℝ] ℝ :=
  (2 * Gsr (s u v) (r v)) • innerSL ℝ u + (4 * Grr (s u v) (r v)) • innerSL ℝ v

lemma hasFDerivAt_A (u v : E) : HasFDerivAt (A u) (dAfun u v) v := by
  have hpair : HasFDerivAt (fun x : E => (s u x, r x))
      ((innerSL ℝ u).prod (2 • innerSL ℝ v)) v :=
    (hasFDerivAt_s u v).prodMk (hasFDerivAt_r v)
  have hcomp := (hasFDerivAt_Gs2 (s u v) (r v)).comp v hpair
  convert hcomp using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [dAfun, dGs, s, r]
  ring

lemma hasFDerivAt_B (u v : E) : HasFDerivAt (B u) (dBfun u v) v := by
  have hpair : HasFDerivAt (fun x : E => (s u x, r x))
      ((innerSL ℝ u).prod (2 • innerSL ℝ v)) v :=
    (hasFDerivAt_s u v).prodMk (hasFDerivAt_r v)
  have hcomp := (hasFDerivAt_Gr2 (s u v) (r v)).comp v hpair
  have h2 := hcomp.const_mul (2 : ℝ)
  convert h2 using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [dBfun, dGr, s, r]
  ring

noncomputable def H (u v : E) : E →L[ℝ] ℝ :=
  A u v • innerSL ℝ u + B u v • innerSL ℝ v

noncomputable def innerLin : E →L[ℝ] (E →L[ℝ] ℝ) := innerSL ℝ

noncomputable def dH (u v : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (dAfun u v).smulRight (innerSL ℝ u) +
    (B u v • innerLin + (dBfun u v).smulRight (innerSL ℝ v))

lemma hasFDerivAt_H (u v : E) : HasFDerivAt (H u) (dH u v) v := by
  have hInner : HasFDerivAt (fun y : E => (innerSL ℝ y : E →L[ℝ] ℝ)) innerLin v := by
    simpa [innerLin] using innerLin.hasFDerivAt
  have hterm1 : HasFDerivAt (fun x : E => A u x • innerSL ℝ u)
      ((dAfun u v).smulRight (innerSL ℝ u)) v :=
    (hasFDerivAt_A u v).smul_const (innerSL ℝ u)
  have hterm2 : HasFDerivAt (fun x : E => B u x • innerSL ℝ x)
      (B u v • innerLin + (dBfun u v).smulRight (innerSL ℝ v)) v := by
    exact (hasFDerivAt_B u v).smul hInner
  have h := hterm1.add hterm2
  convert h using 1

lemma fderiv_zonal8 (u v : E) : fderiv ℝ (zonal8 u) v = H u v := by
  simpa [H, A, B] using (hasFDerivAt_zonal8 u v).fderiv

lemma fderiv_H (u v : E) : fderiv ℝ (H u) v = dH u v :=
  (hasFDerivAt_H u v).fderiv

lemma fderiv_fderiv_zonal8 (u v : E) :
    fderiv ℝ (fderiv ℝ (zonal8 u)) v = dH u v := by
  have hfun : fderiv ℝ (zonal8 u) = H u := by
    funext x
    exact fderiv_zonal8 u x
  rw [hfun]
  exact fderiv_H u v

lemma dH_apply (u v w1 w2 : E) :
    dH u v w1 w2 =
      (Gss (s u v) (r v) * ⟪u, w1⟫_ℝ + 2 * Gsr (s u v) (r v) * ⟪v, w1⟫_ℝ) *
          ⟪u, w2⟫_ℝ
      + (2 * Gsr (s u v) (r v) * ⟪u, w1⟫_ℝ +
            4 * Grr (s u v) (r v) * ⟪v, w1⟫_ℝ) * ⟪v, w2⟫_ℝ
      + B u v * ⟪w1, w2⟫_ℝ := by
  unfold dH dAfun dBfun
  simp [innerLin, s, r]
  ring



theorem zonal8_harmonic (u : E) (hu : ‖u‖ = 1) :
    Laplacian.laplacian (zonal8 u) = 0 := by
  funext v
  simp only [Pi.zero_apply]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (zonal8 u)
    (EuclideanSpace.basisFun (Fin 8) ℝ)]
  set b := EuclideanSpace.basisFun (Fin 8) ℝ
  have hterm : ∀ i : Fin 8,
      iteratedFDeriv ℝ 2 (zonal8 u) v ![b i, b i] = dH u v (b i) (b i) := by
    intro i
    rw [iteratedFDeriv_two_apply]
    change (fderiv ℝ (fderiv ℝ (zonal8 u)) v) (b i) (b i) = dH u v (b i) (b i)
    rw [fderiv_fderiv_zonal8]
  simp_rw [hterm]
  have hcross : (∑ i : Fin 8, ⟪u, b i⟫_ℝ * ⟪v, b i⟫_ℝ) = ⟪u, v⟫_ℝ := by
    have h := b.sum_inner_mul_inner u v
    simpa [real_inner_comm] using h
  have hself : (∑ i : Fin 8, ⟪b i, b i⟫_ℝ) = 8 := by
    simp [b]
  have hsum :
      (∑ i : Fin 8, dH u v (b i) (b i)) =
        Gss (s u v) (r v) + 4 * Gsr (s u v) (r v) * s u v +
          4 * Grr (s u v) (r v) * r v + 16 * Gr (s u v) (r v) := by
    calc
      (∑ i : Fin 8, dH u v (b i) (b i))
          = ∑ i : Fin 8,
              (Gss (s u v) (r v) * ⟪u, b i⟫_ℝ ^ 2 +
                4 * Gsr (s u v) (r v) * (⟪u, b i⟫_ℝ * ⟪v, b i⟫_ℝ) +
                4 * Grr (s u v) (r v) * ⟪v, b i⟫_ℝ ^ 2 +
                B u v * ⟪b i, b i⟫_ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [dH_apply]
            ring
      _ = Gss (s u v) (r v) * (∑ i : Fin 8, ⟪u, b i⟫_ℝ ^ 2) +
            4 * Gsr (s u v) (r v) * (∑ i : Fin 8, ⟪u, b i⟫_ℝ * ⟪v, b i⟫_ℝ) +
            4 * Grr (s u v) (r v) * (∑ i : Fin 8, ⟪v, b i⟫_ℝ ^ 2) +
            B u v * (∑ i : Fin 8, ⟪b i, b i⟫_ℝ) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = Gss (s u v) (r v) * (‖u‖ ^ 2) +
            4 * Gsr (s u v) (r v) * ⟪u, v⟫_ℝ +
            4 * Grr (s u v) (r v) * (‖v‖ ^ 2) +
            B u v * 8 := by
            rw [OrthonormalBasis.sum_sq_inner_left b u, hcross,
              OrthonormalBasis.sum_sq_inner_left b v, hself]
      _ = Gss (s u v) (r v) + 4 * Gsr (s u v) (r v) * s u v +
            4 * Grr (s u v) (r v) * r v + 16 * Gr (s u v) (r v) := by
            unfold s r B
            rw [hu]
            norm_num
            change 2 * Gr (⟪u, v⟫_ℝ) (‖v‖ ^ 2) * 8 =
              16 * Gr (⟪u, v⟫_ℝ) (‖v‖ ^ 2)
            ring
  rw [hsum]
  unfold Gss Gsr Grr Gr
  ring


/-- The corrected degree-8 Gegenbauer polynomial `C_8^{(3)}`. -/
noncomputable def C8 (t : ℝ) : ℝ :=
  11520 * t ^ 8 - 16128 * t ^ 6 + 6720 * t ^ 4 - 840 * t ^ 2 + 15

/-- On nonzero vectors the `G` polynomial is `‖v‖^8 C8(⟪u,v⟫ / ‖v‖)`. -/
lemma zonal8_eq_C8 (u v : E) (hv : ‖v‖ ≠ 0) :
    zonal8 u v = ‖v‖ ^ 8 * C8 (⟪u, v⟫_ℝ / ‖v‖) := by
  unfold zonal8 G C8 s r
  field_simp [hv]

/-- A finite root shell carrying the exact E8 inner-product distribution
relative to a fixed root `v`. -/
noncomputable def fiber (R : Finset E) (v : E) (c : ℝ) : Finset E := by
  classical
  exact R.filter (fun r => ⟪r, v⟫_ℝ = c)

structure E8RootShell (R : Finset E) (v : E) : Prop where
  card_eq : R.card = 240
  root_norm_sq : ∀ r ∈ R, ‖r‖ ^ 2 = 2
  base_norm_sq : ‖v‖ ^ 2 = 2
  cover : ∀ r ∈ R,
    ⟪r, v⟫_ℝ = 0 ∨ ⟪r, v⟫_ℝ = 1 ∨ ⟪r, v⟫_ℝ = -1 ∨
      ⟪r, v⟫_ℝ = 2 ∨ ⟪r, v⟫_ℝ = -2
  count_zero : (fiber R v 0).card = 126
  count_one : (fiber R v 1).card = 56
  count_neg_one : (fiber R v (-1)).card = 56
  count_two : (fiber R v 2).card = 1
  count_neg_two : (fiber R v (-2)).card = 1

lemma shell_sum_generic (R : Finset E) (v : E) (f : ℝ → ℝ)
    (hcover : ∀ r ∈ R, ⟪r, v⟫_ℝ = 0 ∨ ⟪r, v⟫_ℝ = 1 ∨ ⟪r, v⟫_ℝ = -1 ∨
      ⟪r, v⟫_ℝ = 2 ∨ ⟪r, v⟫_ℝ = -2)
    (hcount0 : (R.filter (fun r => ⟪r, v⟫_ℝ = 0)).card = 126)
    (hcount1 : (R.filter (fun r => ⟪r, v⟫_ℝ = 1)).card = 56)
    (hcountm1 : (R.filter (fun r => ⟪r, v⟫_ℝ = -1)).card = 56)
    (hcount2 : (R.filter (fun r => ⟪r, v⟫_ℝ = 2)).card = 1)
    (hcountm2 : (R.filter (fun r => ⟪r, v⟫_ℝ = -2)).card = 1) :
    (∑ r ∈ R, f ⟪r, v⟫_ℝ) =
      126 * f 0 + 56 * f 1 + 56 * f (-1) + f 2 + f (-2) := by
  classical
  have hmap : ∀ r ∈ R, ⟪r, v⟫_ℝ ∈ ({0, 1, -1, 2, -2} : Finset ℝ) := by
    intro r hr
    rcases hcover r hr with h | h | h | h | h <;> simp [h]
  have hfib := Finset.sum_fiberwise_of_maps_to' (s := R)
    (t := ({0, 1, -1, 2, -2} : Finset ℝ))
    (g := fun r : E => ⟪r, v⟫_ℝ) (f := f) hmap
  rw [← hfib]
  rw [Finset.sum_insert (by norm_num : (0 : ℝ) ∉ ({1, -1, 2, -2} : Finset ℝ))]
  rw [Finset.sum_insert (by norm_num : (1 : ℝ) ∉ ({-1, 2, -2} : Finset ℝ))]
  rw [Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({2, -2} : Finset ℝ))]
  rw [Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({-2} : Finset ℝ))]
  rw [Finset.sum_singleton]
  simp [hcount0, hcount1, hcountm1, hcount2, hcountm2]
  ring

lemma shell_sum_of_E8RootShell {R : Finset E} {v : E} (h : E8RootShell R v)
    (f : ℝ → ℝ) :
    (∑ r ∈ R, f ⟪r, v⟫_ℝ) =
      126 * f 0 + 56 * f 1 + 56 * f (-1) + f 2 + f (-2) := by
  have hc0 : (R.filter (fun r => ⟪r, v⟫_ℝ = 0)).card = 126 := by
    simpa [fiber] using h.count_zero
  have hc1 : (R.filter (fun r => ⟪r, v⟫_ℝ = 1)).card = 56 := by
    simpa [fiber] using h.count_one
  have hcm1 : (R.filter (fun r => ⟪r, v⟫_ℝ = -1)).card = 56 := by
    simpa [fiber] using h.count_neg_one
  have hc2 : (R.filter (fun r => ⟪r, v⟫_ℝ = 2)).card = 1 := by
    simpa [fiber] using h.count_two
  have hcm2 : (R.filter (fun r => ⟪r, v⟫_ℝ = -2)).card = 1 := by
    simpa [fiber] using h.count_neg_two
  exact shell_sum_generic R v f h.cover hc0 hc1 hcm1 hc2 hcm2

/-- The W(E8)-invariant root-power-sum degree-8 polynomial
`P8(v) = sum_{r in R} (r·v)^8 - 30 (v·v)^4`. -/
noncomputable def P8RootSum (R : Finset E) (v : E) : ℝ :=
  (∑ r ∈ R, ⟪r, v⟫_ℝ ^ 8) - 30 * (‖v‖ ^ 2) ^ 4

/-- On a 240-root shell with multiplicities `(126,56,56,1,1)`, `P8(v) = 144`. -/
theorem P8RootSum_eq_144 {R : Finset E} {v : E} (h : E8RootShell R v) :
    P8RootSum R v = 144 := by
  unfold P8RootSum
  rw [shell_sum_of_E8RootShell h (fun x : ℝ => x ^ 8)]
  rw [h.base_norm_sq]
  norm_num

/-- Nonvanishing of the root-power-sum `P8` on the E8 root shell `n = 1`. -/
theorem e8_root_shell_P8_ne_zero {R : Finset E} {v : E} (h : E8RootShell R v) :
    P8RootSum R v ≠ 0 := by
  rw [P8RootSum_eq_144 h]
  norm_num

/-- The zonal8 sum over the shell, normalized on roots of norm squared 2:
`sum_{r in R} ‖v‖^8 C8((r·v)/2)`. -/
noncomputable def P8ZonalShell (R : Finset E) (v : E) : ℝ :=
  ∑ r ∈ R, (‖v‖ ^ 2) ^ 4 * C8 (⟪r, v⟫_ℝ / 2)

/-- The zonal8 Gegenbauer sum on the root shell is `103680 = 720 * 144`. -/
theorem P8ZonalShell_eq_103680 {R : Finset E} {v : E} (h : E8RootShell R v) :
    P8ZonalShell R v = 103680 := by
  unfold P8ZonalShell
  rw [← Finset.mul_sum]
  rw [shell_sum_of_E8RootShell h (fun x : ℝ => C8 (x / 2))]
  rw [h.base_norm_sq]
  norm_num [C8]

end BerggrenZeta.E8HarmonicDelta
