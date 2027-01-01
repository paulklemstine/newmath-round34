import BerggrenZeta.Defs
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Summability of the Berggren Dirichlet series

We show `n ↦ g n * n^(-s)` is absolutely summable for `Re s > 1`, by comparison
with the divisor function `σ₀(n) = #(divisors n)` whose Dirichlet series is
`ζ(s)^2`.
-/

namespace BerggrenZeta

open Complex ArithmeticFunction
open scoped ArithmeticFunction

/-- `2^(ω(n)) ≤ d(n)` for `n ≠ 0`. -/
lemma two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    (2 : ℕ) ^ n.primeFactors.card ≤ (Nat.divisors n).card := by
  rw [Nat.card_divisors hn]
  calc (2 : ℕ) ^ n.primeFactors.card
      = ∏ p ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hpos : 0 < n.factorization p := hp'.factorization_pos_of_dvd hn hdvd
        omega

lemma norm_g_le_card_divisors (n : ℕ) :
    ‖g n‖ ≤ ((Nat.divisors n).card : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp [g_zero, Nat.divisors_zero]
  · rw [g_apply]
    by_cases hadm : admissible n
    · rw [if_pos hadm, norm_pow, Complex.norm_ofNat]
      have h := two_pow_card_primeFactors_le_card_divisors hn
      have h' : ((2 : ℝ) ^ n.primeFactors.card) ≤ ((Nat.divisors n).card : ℝ) := by
        exact_mod_cast h
      simpa using h'
    · rw [if_neg hadm, norm_zero]
      positivity

/-- `σ₀` as a `ℂ`-valued arithmetic function equals the Dirichlet convolution `ζ * ζ`. -/
lemma sigma_zero_coe_eq_zeta_mul_zeta :
    ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
      = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  rw [← ArithmeticFunction.natCoe_mul]
  congr 1
  rw [← ArithmeticFunction.pow_zero_eq_zeta]
  exact (ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)).symm

lemma LSeriesSummable_sigma_zero {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) s := by
  have hz : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s := by
    simpa using (LSeriesSummable_zeta_iff.mpr hs)
  have hzC : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
    simpa [ArithmeticFunction.natCoe_apply] using hz
  have hmul : LSeriesSummable
      (fun n : ℕ => (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n)) s :=
    ArithmeticFunction.LSeriesSummable_mul hzC hzC
  have heq : (fun n : ℕ => (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n))
      = (fun n : ℕ => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) := by
    ext n
    rw [← sigma_zero_coe_eq_zeta_mul_zeta]
    rfl
  rwa [heq] at hmul

/-- Absolute summability of the Berggren Dirichlet series for `Re s > 1`. -/
lemma summable_norm_g_mul {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖g n * (n : ℂ) ^ (-s)‖) := by
  let d : ℕ → ℂ := fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)
  have hd : LSeriesSummable d s := LSeriesSummable_sigma_zero hs
  have hdnorm : Summable (fun n : ℕ => ‖LSeries.term d s n‖) :=
    (summable_norm_iff.mpr hd)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hdnorm
  rcases eq_or_ne n 0 with rfl | hn
  · simp [g_zero]
  · rw [LSeries.norm_term_eq]
    simp only [hn, if_false]
    have hnum : ‖g n‖ ≤ ‖d n‖ := by
      have : d n = ((Nat.divisors n).card : ℂ) := by
        simp [d, ArithmeticFunction.sigma_zero_apply]
      rw [this, Complex.norm_natCast]
      exact norm_g_le_card_divisors n
    have hden : ‖(n : ℂ) ^ (-s)‖ = 1 / (n : ℝ) ^ s.re := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) (-s)]
      simp [Real.rpow_neg (Nat.cast_nonneg n)]
    rw [norm_mul, hden]
    calc ‖g n‖ * (1 / (n : ℝ) ^ s.re)
        ≤ ‖d n‖ * (1 / (n : ℝ) ^ s.re) := by gcongr
      _ = ‖d n‖ / (n : ℝ) ^ s.re := by ring

end BerggrenZeta
