-- Prove2me bridge: proof source copied from the accepted Prove2me submission
-- theorem RationalLargeSieve.primitive_detector (theorem_id 18a07704-7716-5608-af60-567b7542fae8)
-- accepted submission_id f57620ba-df56-47dc-bd9c-b1f685e9f68a
-- https://prove2.me/api/v1/theorems/18a07704-7716-5608-af60-567b7542fae8
-- Adaptations: final `theorem solution` renamed to `RationalLargeSieve.primitive_detector`;
-- all definitions in the same source kept as platform lemmas; proof body unchanged.
import Mathlib
import Definitions.Def_RationalLargeSieve_pairs

/-!
Credits. The mathematics formalized here is not ours.
* E. Glazer (project director; manuscript written with GPT-6.3 Astra), "Prime gaps of at most 158",
  Appendix D, section D.2 (pair decomposition), equations (rat:mask) and (rat:detect).
  github.com/elliotglazer/astra-6-3-math (v2.0.0).
* The method: M. P. Young, Acta Arith. 214 (2024), 39-88.
Only the Lean statements and proofs in this file are new. Full list: gaps156/CREDITS.md.
-/

namespace RationalLargeSieve
open Complex DirichletCharacter
open scoped ComplexConjugate

/-! ### Pair decomposition, part 1: the product kernel and the mask (rat:mask) -/

section PairKernel

theorem inv_apply_conj {n : ℕ} (ψ : DirichletCharacter ℂ n) (a : ZMod n) :
    ψ⁻¹ a = conj (ψ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
    have : ‖ψ a‖ = 1 := by
      obtain ⟨u, rfl⟩ := ha
      exact ψ.unit_norm_eq_one u
    exact Complex.inv_eq_conj this
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, map_zero]

theorem natCast_isUnit_iff {m : ℕ} (a : ℕ) : IsUnit (a : ZMod m) ↔ Nat.Coprime a m :=
  ZMod.isUnit_iff_coprime a m

theorem changeLevel_natCast {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n) {a : ℕ}
    (ha : Nat.Coprime a m) : changeLevel hm χ (a : ZMod m) = χ (a : ZMod n) := by
  have h := changeLevel_eq_cast_of_dvd' χ hm (a := (a : ℤ))
    (Nat.isCoprime_iff_coprime.mpr ha)
  simpa using h

variable {q₁ q₂ k : ℕ}

theorem pairChar_apply (χ₁ : DirichletCharacter ℂ q₁) (θ₁ : DirichletCharacter ℂ k)
    (χ₂ : DirichletCharacter ℂ q₂) (θ₂ : DirichletCharacter ℂ k) (a : ℕ) :
    pairChar χ₁ θ₁ χ₂ θ₂ (a : ZMod (q₁ * q₂ * k)) =
      χ₁ (a : ZMod q₁) * θ₁ (a : ZMod k) * conj (χ₂ (a : ZMod q₂) * θ₂ (a : ZMod k)) := by
  by_cases ha : Nat.Coprime a (q₁ * q₂ * k)
  · unfold pairChar
    rw [MulChar.mul_apply, inv_apply_conj, MulChar.mul_apply, MulChar.mul_apply,
      changeLevel_natCast _ _ ha, changeLevel_natCast _ _ ha, changeLevel_natCast _ _ ha,
      changeLevel_natCast _ _ ha]
  · rw [MulChar.map_nonunit _ (by rwa [natCast_isUnit_iff])]
    have h3 : ¬ (Nat.Coprime a q₁ ∧ Nat.Coprime a q₂ ∧ Nat.Coprime a k) := by
      rintro ⟨h1, h2, h3⟩
      exact ha ((h1.mul_right h2).mul_right h3)
    by_cases h1 : Nat.Coprime a q₁
    · by_cases h2 : Nat.Coprime a q₂
      · have hk : ¬ Nat.Coprime a k := fun h => h3 ⟨h1, h2, h⟩
        rw [MulChar.map_nonunit θ₁ (by rwa [natCast_isUnit_iff])]; simp
      · rw [MulChar.map_nonunit χ₂ (by rwa [natCast_isUnit_iff])]; simp
    · rw [MulChar.map_nonunit χ₁ (by rwa [natCast_isUnit_iff])]; simp

theorem conj_ratio_cpow (a b : ℕ) (t : ℝ) :
    conj (((a : ℂ) / (b : ℂ)) ^ ((t : ℂ) * I)) = ((a : ℂ) / (b : ℂ)) ^ ((-t : ℂ) * I) := by
  have e : ((a : ℂ) / (b : ℂ)) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have harg : (((a : ℝ) / (b : ℝ) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
  rw [e]
  have := Complex.cpow_conj (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) ((t : ℂ) * I) harg
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at this
  rw [← this]; congr 1; ring

/-- Expanding the square: the product of the kernel of row 1 with the conjugate kernel of row 2
is the kernel of the quotient character at the time difference. -/
theorem bracket_mul_conj (χ₁ : DirichletCharacter ℂ q₁) (θ₁ : DirichletCharacter ℂ k)
    (χ₂ : DirichletCharacter ℂ q₂) (θ₂ : DirichletCharacter ℂ k) (t₁ t₂ : ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    (χ₁ (a : ZMod q₁) * θ₁ (a : ZMod k)) * conj (χ₁ (b : ZMod q₁) * θ₁ (b : ZMod k)) *
        ((a : ℂ) / (b : ℂ)) ^ ((t₁ : ℂ) * I) *
      conj ((χ₂ (a : ZMod q₂) * θ₂ (a : ZMod k)) * conj (χ₂ (b : ZMod q₂) * θ₂ (b : ZMod k)) *
        ((a : ℂ) / (b : ℂ)) ^ ((t₂ : ℂ) * I)) =
      bracket (pairChar χ₁ θ₁ χ₂ θ₂) (t₁ - t₂) a b := by
  unfold bracket
  rw [pairChar_apply, pairChar_apply]
  have hne : ((a : ℂ) / (b : ℂ)) ≠ 0 := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    positivity
  have ht : ((a : ℂ) / (b : ℂ)) ^ (((t₁ - t₂ : ℝ) : ℂ) * I) =
      ((a : ℂ) / (b : ℂ)) ^ ((t₁ : ℂ) * I) * ((a : ℂ) / (b : ℂ)) ^ ((-t₂ : ℂ) * I) := by
    rw [← cpow_add _ _ hne]; congr 1; push_cast; ring
  rw [ht, map_mul, map_mul, conj_ratio_cpow]
  simp only [map_mul, conj_conj]
  ring

/-- (rat:mask): a character of level `m` equals its primitive character masked by coprimality
to any `D ∣ m` that carries the primes of `m` not dividing the conductor. -/
theorem mask {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) {D : ℕ} (hD : D ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ ψ.conductor ∨ p ∣ D) (a : ℕ) :
    ψ (a : ZMod m) =
      if Nat.Coprime a D then ψ.primitiveCharacter (a : ZMod ψ.conductor) else 0 := by
  by_cases ha : Nat.Coprime a m
  · rw [if_pos (ha.coprime_dvd_right hD)]
    have := primitiveCharacter_apply_of_isCoprime ψ (a := (a : ℤ))
      (Nat.isCoprime_iff_coprime.mpr ha)
    simpa using this.symm
  · rw [MulChar.map_nonunit _ (by rwa [natCast_isUnit_iff])]
    split_ifs with hc
    · obtain ⟨p, hpp, hpa, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp ha
      rcases hp p hpp hpm with h | h
      · have : ¬ Nat.Coprime a ψ.conductor :=
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpp, hpa, h⟩
        rw [MulChar.map_nonunit _ (by rwa [natCast_isUnit_iff])]
      · exact absurd hc (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpp, hpa, h⟩)
    · rfl

/-- The masked kernel: the form used in `B_J(s)` of section D.4. -/
theorem bracket_mask {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) {D : ℕ} (hD : D ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ ψ.conductor ∨ p ∣ D) (t : ℝ) (a b : ℕ) :
    bracket ψ t a b =
      if Nat.Coprime (a * b) D then bracket ψ.primitiveCharacter t a b else 0 := by
  unfold bracket
  rw [mask ψ hD hp a, mask ψ hD hp b]
  have e : Nat.Coprime (a * b) D ↔ Nat.Coprime a D ∧ Nat.Coprime b D := Nat.coprime_mul_iff_left
  by_cases h1 : Nat.Coprime a D
  · by_cases h2 : Nat.Coprime b D
    · rw [if_pos h1, if_pos h2, if_pos (e.mpr ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h => h2 (e.mp h).2)]; simp
  · rw [if_neg h1, if_neg (fun h => h1 (e.mp h).1)]; simp

/-- Rows of equal parity have an even quotient character. -/
theorem pairChar_even [NeZero (q₁ * q₂ * k)] (χ₁ : DirichletCharacter ℂ q₁)
    (θ₁ : DirichletCharacter ℂ k) (χ₂ : DirichletCharacter ℂ q₂) (θ₂ : DirichletCharacter ℂ k)
    (h : χ₁ (-1) * θ₁ (-1) = χ₂ (-1) * θ₂ (-1)) : (pairChar χ₁ θ₁ χ₂ θ₂).Even := by
  have cl : ∀ {n : ℕ} (hn : n ∣ q₁ * q₂ * k) (χ : DirichletCharacter ℂ n),
      changeLevel hn χ (-1) = χ (-1) := by
    intro n hn χ
    have := changeLevel_eq_cast_of_dvd' χ hn (a := (-1 : ℤ)) (by
      rw [Int.isCoprime_iff_gcd_eq_one]; simp)
    simpa using this
  unfold DirichletCharacter.Even pairChar
  rw [MulChar.mul_apply, inv_apply_conj, MulChar.mul_apply, MulChar.mul_apply, cl, cl, cl, cl, h]
  have hsq : ∀ {n : ℕ} (χ : DirichletCharacter ℂ n), χ (-1) = 1 ∨ χ (-1) = -1 := fun χ =>
    χ.even_or_odd
  rcases hsq χ₂ with h2 | h2 <;> rcases hsq θ₂ with h3 | h3 <;> simp [h2, h3]

theorem primitiveCharacter_even {m : ℕ} [NeZero m] {ψ : DirichletCharacter ℂ m} (h : ψ.Even) :
    ψ.primitiveCharacter.Even := by
  have := primitiveCharacter_apply_of_isCoprime ψ (a := (-1 : ℤ)) (by
    rw [Int.isCoprime_iff_gcd_eq_one]; simp)
  unfold DirichletCharacter.Even at *
  simpa [h] using this

end PairKernel
/-! ### Pair decomposition, part 2: the exact detectors (rat:detect) -/

section Detector
open scoped ArithmeticFunction.Moebius

variable {n : ℕ} [NeZero n]

theorem mem_redKer {e : ℕ} (he : e ∣ n) (u : (ZMod n)ˣ) :
    u ∈ redKer n e ↔ u ∈ (ZMod.unitsMap he).ker := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val]
  simp [redKer]

/-- Orthogonality on the kernel: the average is the indicator that the conductor divides `e`. -/
theorem kerAvg_eq (ψ : DirichletCharacter ℂ n) {e : ℕ} (he : e ∣ n) :
    kerAvg ψ e = if ψ.conductor ∣ e then 1 else 0 := by
  classical
  set H := (ZMod.unitsMap he).ker with hH
  let f : H →* ℂ := (Units.coeHom ℂ).comp (ψ.toUnitHom.comp H.subtype)
  have hsum : ∑ u ∈ redKer n e, ψ (u : ZMod n) = ∑ g : H, f g := by
    rw [Finset.sum_subtype (redKer n e) (fun u => mem_redKer he u) (fun u => ψ (u : ZMod n))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [f]
  have hcard : (redKer n e).card = Fintype.card H := by
    rw [Fintype.card_of_subtype (redKer n e) (fun u => mem_redKer he u)]
  have hf : f = 1 ↔ ψ.conductor ∣ e := by
    rw [← mem_conductorSet_iff_conductor_dvd ψ he, mem_conductorSet_iff,
      factorsThrough_iff_ker_unitsMap he]
    constructor
    · intro h u hu
      have := DFunLike.congr_fun h ⟨u, hu⟩
      simp only [f, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        Units.coeHom_apply, MonoidHom.one_apply] at this
      rw [MonoidHom.mem_ker]
      exact Units.ext this
    · intro h
      ext g
      have := h g.2
      rw [MonoidHom.mem_ker] at this
      have h2 := congrArg (fun x : ℂˣ => (x : ℂ)) this
      simpa [f] using h2
  unfold kerAvg
  rw [hsum, hcard, sum_hom_units f]
  by_cases h : ψ.conductor ∣ e
  · rw [if_pos (hf.mpr h), if_pos h]
    have : (Fintype.card H : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact div_self this
  · rw [if_neg (fun h' => h (hf.mp h')), if_neg h]; simp

theorem sum_moebius_divisors (M : ℕ) :
    ∑ d ∈ M.divisors, (μ d : ℂ) = if M = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℂ => F M)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa using h

theorem dvd_div_iff_aux {n C M d : ℕ} (hM : n = C * M) (hC : C ≠ 0) (hdn : d ∣ n) (hd0 : 0 < d) :
    C ∣ n / d ↔ d ∣ M := by
  constructor
  · rintro ⟨j, hj⟩
    have h1 : n = d * (C * j) := by rw [← hj, Nat.mul_div_cancel' hdn]
    have h2 : C * M = C * (d * j) := by rw [← hM, h1]; ring
    exact ⟨j, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hC) h2⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [hM, hj, show C * (d * j) = d * (C * j) by ring, Nat.mul_div_cancel_left _ hd0]

open Classical in
/-- (rat:detect): Möbius inversion over the kernels detects primitivity exactly. -/
theorem primitive_detector_aux (ψ : DirichletCharacter ℂ n) :
    ∑ d ∈ n.divisors, (μ d : ℂ) * kerAvg ψ (n / d) = if ψ.IsPrimitive then 1 else 0 := by
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨C, hCdef⟩ : ∃ C, C = ψ.conductor := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n = C * M := by rw [hCdef]; exact ψ.conductor_dvd_level
  have hC : C ≠ 0 := by rw [hCdef]; exact ψ.conductor_ne_zero
  have hM0 : M ≠ 0 := by rintro rfl; exact hn (by simpa using hM)
  have step : ∀ d ∈ n.divisors, (μ d : ℂ) * kerAvg ψ (n / d) =
      if d ∣ M then (μ d : ℂ) else 0 := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [kerAvg_eq ψ (Nat.div_dvd_of_dvd hdn), ← hCdef]
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    have e := dvd_div_iff_aux hM hC hdn hd0
    by_cases h : d ∣ M
    · rw [if_pos (e.mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl step, ← Finset.sum_filter]
  have hfilter : n.divisors.filter (fun d => d ∣ M) = M.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hM0⟩
    · rintro ⟨h, _⟩; exact ⟨⟨h.trans ⟨C, by rw [hM]; ring⟩, hn⟩, h⟩
  rw [hfilter, sum_moebius_divisors]
  have : M = 1 ↔ ψ.IsPrimitive := by
    rw [isPrimitive_def, ← hCdef]
    constructor
    · rintro rfl; rw [hM, mul_one]
    · intro h
      have : C * M = C * 1 := by rw [← hM, mul_one, h]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hC) this
  by_cases h : M = 1
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

/-- The first detector: `∑_{d ∣ (a,b)} μ(d)` is the indicator of coprimality. -/
theorem coprime_detector (a b : ℕ) :
    ∑ d ∈ (Nat.gcd a b).divisors, (μ d : ℂ) = if Nat.gcd a b = 1 then 1 else 0 :=
  sum_moebius_divisors _

end Detector
end RationalLargeSieve

open RationalLargeSieve Complex DirichletCharacter in
theorem RationalLargeSieve.primitive_detector :
    ∀ (n : ℕ) [NeZero n] (ψ : DirichletCharacter ℂ n),
      (ψ.IsPrimitive → ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * kerAvg ψ (n / d) = 1) ∧
      (¬ ψ.IsPrimitive → ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * kerAvg ψ (n / d) = 0) :=
  fun n _ ψ => by
    classical
    have h := RationalLargeSieve.primitive_detector_aux ψ
    constructor
    · intro hp; rw [if_pos hp] at h; exact h
    · intro hp; rw [if_neg hp] at h; exact h
