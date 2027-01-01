import Mathlib

/-!
# Oriented-double spectral zeta and the primitive area denominator

The catalog file `NumberTheory/SpectralZeta.lean` defines

`Mobius.OInt.spectralZetaC s = ζ(s)^2 * (1 - 2^{-s})`

and proves that on `1 < Re s` it equals the Euler product of the oriented
double.  The primitive Pythagorean-area denominator is

`D(s) = (1 + 2^{-2s}) * ζ(4s)`.

Here we record the exact algebraic identity linking the two:
the ratio `spectralZetaC(2s) / spectralZetaC(4s)` supplies the factor
`(1 + 2^{-2s})` after cancelling the common `(1 - 2^{-2s})`.

Everything in this file is algebraic (no analytic continuation is assumed).
-/

namespace BerggrenZeta

open Complex

/-- The catalog's continued oriented-double spectral zeta function. -/
noncomputable def spectralZetaC (s : ℂ) : ℂ :=
  riemannZeta s ^ 2 * (1 - (2 : ℂ) ^ (-s))

/-- The period point `2πi / log 2` of the ramified prime `2`. -/
noncomputable def periodPoint : ℂ :=
  ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

/-- Odd quarter-period points, where `1 + 2^{-2s}` vanishes. -/
noncomputable def quarterPeriod (m : ℤ) : ℂ :=
  -((2 * m + 1 : ℤ) : ℂ) * periodPoint / 4

/-- The core denominator `(1 + 2^{-2s}) ζ(4s)` of the primitive area zeta. -/
noncomputable def areaDenom (s : ℂ) : ℂ :=
  (1 + (2 : ℂ) ^ (-2 * s)) * riemannZeta (4 * s)

/-- The oriented-area zeta with an arbitrary numerator `A` (in the application,
`A = A_all = ξ_{B₂}`). -/
noncomputable def areaZeta (A : ℂ → ℂ) (s : ℂ) : ℂ :=
  A s / areaDenom s

/-- The same expression written as a quotient of oriented spectral zeta values. -/
noncomputable def areaZetaSpectral (A : ℂ → ℂ) (s : ℂ) : ℂ :=
  A s * spectralZetaC (2 * s) * riemannZeta (4 * s) /
    (riemannZeta (2 * s) ^ 2 * spectralZetaC (4 * s))

lemma two_cpow_neg_four_mul (s : ℂ) :
    (2 : ℂ) ^ (-(4 * s)) = ((2 : ℂ) ^ (-(2 * s))) ^ 2 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [Complex.cpow_def_of_ne_zero h2, Complex.cpow_def_of_ne_zero h2]
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

/-- The key hypothesis-free identity: the common factor `1 - 2^{-2s}` cancels
between `spectralZetaC(2s)` and `spectralZetaC(4s)`. -/
theorem spectralZetaC_four_mul_zeta_two (s : ℂ) :
    spectralZetaC (4 * s) * riemannZeta (2 * s) ^ 2 =
      spectralZetaC (2 * s) * riemannZeta (4 * s) ^ 2 *
        (1 + (2 : ℂ) ^ (-2 * s)) := by
  let a : ℂ := (2 : ℂ) ^ (-(2 * s))
  have ha : (2 : ℂ) ^ (-2 * s) = a := by
    simp only [a]
    rw [show (-2 * s : ℂ) = -(2 * s) by ring]
  have hpow : (2 : ℂ) ^ (-(4 * s)) = a ^ 2 := two_cpow_neg_four_mul s
  have h2s : spectralZetaC (2 * s) = riemannZeta (2 * s) ^ 2 * (1 - a) := by
    unfold spectralZetaC
    rfl
  have h4s : spectralZetaC (4 * s) = riemannZeta (4 * s) ^ 2 * (1 - a ^ 2) := by
    unfold spectralZetaC
    rw [hpow]
  rw [h2s, h4s, ha]
  ring

/-- **Oriented spectral-zeta quotient identity.**  On the domain where the
denominators do not vanish, the primitive area denominator equals the
oriented-double spectral quotient from round 10's catalog mining. -/
theorem areaZeta_eq_spectralZeta (A : ℂ → ℂ) (s : ℂ)
    (h2 : riemannZeta (2 * s) ≠ 0)
    (h4 : spectralZetaC (4 * s) ≠ 0) :
    areaZeta A s = areaZetaSpectral A s := by
  set a : ℂ := (2 : ℂ) ^ (-(2 * s)) with ha
  have hpow : (2 : ℂ) ^ (-(4 * s)) = a ^ 2 := by
    rw [ha]
    exact two_cpow_neg_four_mul s
  have hzeta4 : riemannZeta (4 * s) ≠ 0 := by
    intro h
    apply h4
    unfold spectralZetaC
    rw [h, hpow]
    ring
  have hxne : (1 : ℂ) - a ^ 2 ≠ 0 := by
    intro h
    apply h4
    unfold spectralZetaC
    rw [hpow, h]
    ring
  have h1px : (1 : ℂ) + a ≠ 0 := by
    intro h
    apply hxne
    have ha1 : a = -1 := by linear_combination h
    rw [ha1]
    ring
  have hkey : spectralZetaC (4 * s) * riemannZeta (2 * s) ^ 2 =
      spectralZetaC (2 * s) * riemannZeta (4 * s) ^ 2 * (1 + a) := by
    have h := spectralZetaC_four_mul_zeta_two s
    have ha' : (2 : ℂ) ^ (-2 * s) = a := by
      rw [ha]
      congr 1
      ring
    simpa [ha', mul_assoc] using h
  have hx4 : (2 : ℂ) ^ (-2 * s) = a := by
    rw [ha]
    congr 1
    ring
  unfold areaZeta areaZetaSpectral areaDenom
  rw [hx4]
  have hden1 : ((1 + a) * riemannZeta (4 * s)) ≠ 0 := mul_ne_zero h1px hzeta4
  have hden2 : riemannZeta (2 * s) ^ 2 * spectralZetaC (4 * s) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h2) h4
  rw [div_eq_div_iff hden1 hden2]
  linear_combination A s * hkey

/-- **Quarter-period denominator zero.**  At every odd quarter-period
`s = -(2m+1) · periodPoint / 4`, the factor `1 + 2^{-2s}` vanishes. -/
theorem one_add_two_cpow_quarterPeriod (m : ℤ) :
    (1 : ℂ) + (2 : ℂ) ^ (-(2 * quarterPeriod m)) = 0 := by
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  have hl : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  rw [hl]
  have hkey : ((Real.log 2 : ℝ) : ℂ) * (-(2 * quarterPeriod m))
      = ((2 * m + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    rw [quarterPeriod, periodPoint]
    push_cast
    field_simp [hlog]
    ring
  rw [hkey]
  -- Reduce to `exp(πi) * exp(m * 2πi) = -1`.
  have hexp : Complex.exp (((2 * m + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I))
      = -1 := by
    have hdecomp : ((2 * m + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)
        = ((Real.pi : ℂ) * Complex.I) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hdecomp, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I]
    ring
  rw [hexp]
  ring

/-- Consequently the `1 + 2^{-2s}` factor of the area denominator vanishes at
every odd quarter-period. -/
theorem areaDenom_factor_quarterPeriod_zero (m : ℤ) :
    (1 : ℂ) + (2 : ℂ) ^ (-2 * quarterPeriod m) = 0 := by
  simpa using one_add_two_cpow_quarterPeriod m

end BerggrenZeta
