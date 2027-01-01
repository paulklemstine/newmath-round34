import Mathlib

namespace BerggrenZeta

noncomputable def perronKernel (θ t : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * Real.cos θ + t * Real.sin θ) / (1 / 4 + t ^ 2)

lemma exp_half_log_eq_sqrt {X : ℝ} (hX : 0 < X) :
    Real.exp (Real.log X / 2) = Real.sqrt X := by
  rw [Real.exp_half, Real.exp_log hX]

theorem perron_pole_leakage (X t : ℝ) (hX : 0 < X) :
    Complex.re ((Real.pi : ℂ) * Complex.exp (((1 / 2 : ℂ) + t * Complex.I) *
        (Real.log X : ℂ)) / ((1 / 2 : ℂ) + t * Complex.I))
      = Real.pi * Real.sqrt X *
        ((1 / 2 : ℝ) * Real.cos (t * Real.log X) + t * Real.sin (t * Real.log X)) /
          (1 / 4 + t ^ 2) := by
  let z : ℂ := ((1 / 2 : ℂ) + t * Complex.I) * (Real.log X : ℂ)
  have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hz_re : z.re = Real.log X / 2 := by
    simp only [z, Complex.mul_re, Complex.add_re, hhalf_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im]
    ring
  have hz_im : z.im = t * Real.log X := by
    simp only [z, Complex.mul_im, Complex.add_im, hhalf_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_im]
    ring
  have hexp_re : (Complex.exp z).re = Real.sqrt X * Real.cos (t * Real.log X) := by
    rw [Complex.exp_re, hz_re, hz_im, exp_half_log_eq_sqrt hX]
  have hexp_im : (Complex.exp z).im = Real.sqrt X * Real.sin (t * Real.log X) := by
    rw [Complex.exp_im, hz_re, hz_im, exp_half_log_eq_sqrt hX]
  have hnum_re : ((Real.pi : ℂ) * Complex.exp z).re =
      Real.pi * (Real.sqrt X * Real.cos (t * Real.log X)) := by
    rw [Complex.re_ofReal_mul, hexp_re]
  have hnum_im : ((Real.pi : ℂ) * Complex.exp z).im =
      Real.pi * (Real.sqrt X * Real.sin (t * Real.log X)) := by
    simp [Complex.mul_im, hexp_im]
  change Complex.re (((Real.pi : ℂ) * Complex.exp z) / ((1 / 2 : ℂ) + t * Complex.I)) = _
  rw [Complex.div_re]
  have hd_re : (((1 / 2 : ℂ) + t * Complex.I).re : ℝ) = 1 / 2 := by simp
  have hd_im : (((1 / 2 : ℂ) + t * Complex.I).im : ℝ) = t := by simp
  have hnorm : Complex.normSq ((1 / 2 : ℂ) + t * Complex.I) = 1 / 4 + t ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [hnum_re, hnum_im, hd_re, hd_im, hnorm]
  field_simp

lemma perron_kernel_abs_le (θ t : ℝ) :
    |perronKernel θ t| ≤ 4 / (1 + |t|) := by
  have hden : 0 < (1 / 4 : ℝ) + t ^ 2 := by positivity
  have hnum : |(1 / 2 : ℝ) * Real.cos θ + t * Real.sin θ| ≤ 1 / 2 + |t| := by
    calc |(1 / 2 : ℝ) * Real.cos θ + t * Real.sin θ|
        ≤ |(1 / 2 : ℝ) * Real.cos θ| + |t * Real.sin θ| := abs_add_le _ _
      _ = (1 / 2) * |Real.cos θ| + |t| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
          norm_num
      _ ≤ (1 / 2) * 1 + |t| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = 1 / 2 + |t| := by ring
  rw [perronKernel, abs_div, abs_of_pos hden]
  calc |(1 / 2 : ℝ) * Real.cos θ + t * Real.sin θ| / ((1 / 4 : ℝ) + t ^ 2)
      ≤ (1 / 2 + |t|) / ((1 / 4 : ℝ) + t ^ 2) := by
        gcongr
    _ ≤ 4 / (1 + |t|) := by
        rw [div_le_div_iff₀ hden (by positivity)]
        have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [htsq]
        nlinarith [sq_nonneg (|t| - 1 / 4), abs_nonneg t]

theorem perron_pole_leakage_bound (X t : ℝ) (hX : 0 < X) :
    |Complex.re ((Real.pi : ℂ) * Complex.exp (((1 / 2 : ℂ) + t * Complex.I) *
        (Real.log X : ℂ)) / ((1 / 2 : ℂ) + t * Complex.I))|
      ≤ Real.pi * Real.sqrt X * (4 / (1 + |t|)) := by
  rw [perron_pole_leakage X t hX]
  have hkrewrite : Real.pi * Real.sqrt X *
        ((1 / 2 : ℝ) * Real.cos (t * Real.log X) + t * Real.sin (t * Real.log X)) /
          (1 / 4 + t ^ 2)
      = (Real.pi * Real.sqrt X) * perronKernel (t * Real.log X) t := by
    simp only [perronKernel]
    rw [mul_div_assoc]
  rw [hkrewrite, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * Real.sqrt X)]
  calc (Real.pi * Real.sqrt X) * |perronKernel (t * Real.log X) t|
      ≤ (Real.pi * Real.sqrt X) * (4 / (1 + |t|)) := by
        gcongr
        exact perron_kernel_abs_le (t * Real.log X) t
    _ = Real.pi * Real.sqrt X * (4 / (1 + |t|)) := by ring

end BerggrenZeta
