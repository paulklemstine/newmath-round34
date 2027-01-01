import BerggrenZeta.EulerProduct

/-!
# Finite-product identity

For every finite set `P` of primes containing `2`,
`∏_{p ∈ P} L_p = (∏ A_p) (∏ B_p) (∏ C_p) (1 + 2^{-s})^{-1}`,
where `L_p` is the Berggren local factor, `A_p` the zeta local factor,
`B_p` the `χ₄`-local factor and `C_p` the `ζ(2s)^{-1}`-local factor.
-/

namespace BerggrenZeta

open Complex
open scoped ArithmeticFunction

lemma chi4_two : chi4 (2 : ZMod 4) = 0 := by
  have h := chi4_nat_eq 2
  norm_num at h ⊢
  exact h

lemma chi4_two_nat : chi4 ((2 : ℕ) : ZMod 4) = 0 := chi4_two

lemma chi4_one_of_mod_four {p : ℕ} (h : p % 4 = 1) : chi4 (p : ZMod 4) = 1 := by
  rw [chi4_nat_eq]
  have h2 : p % 2 ≠ 0 := by omega
  simp [h2, h]

lemma chi4_three_of_mod_four {p : ℕ} (h : p % 4 = 3) : chi4 (p : ZMod 4) = -1 := by
  rw [chi4_nat_eq]
  have h2 : p % 2 ≠ 0 := by omega
  have h1 : p % 4 ≠ 1 := by omega
  simp [h2, h1]

lemma cpow_neg_two_mul (p : ℕ) (s : ℂ) :
    (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
  have h : -(2 * s) = (-s) * ((2 : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.cpow_mul_nat]

lemma one_sub_x_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : (1 : ℂ) - x ≠ 0 := by
  intro h
  have : x = 1 := by linear_combination -h
  rw [this, norm_one] at hx
  exact lt_irrefl _ hx

lemma one_add_x_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : (1 : ℂ) + x ≠ 0 := by
  intro h
  have : x = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hx
  exact lt_irrefl _ hx

lemma finite_product_identity {s : ℂ} (hs : 1 < s.re) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P →
      (∏ p ∈ P, (∑' e : ℕ, f s (p ^ e))) =
        (∏ p ∈ P, (1 - (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - (p : ℂ) ^ (-(2 * s)))) *
        (1 + (2 : ℂ) ^ (-s))⁻¹ := by
  intro P hP h2
  have h2term :
      (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹ *
        (1 - chi4 ((2 : ℕ) : ZMod 4) * ((2 : ℕ) : ℂ) ^ (-s))⁻¹ *
        (1 - ((2 : ℕ) : ℂ) ^ (-(2 * s))) = 1 + ((2 : ℕ) : ℂ) ^ (-s) := by
    rw [show chi4 ((2 : ℕ) : ZMod 4) = 0 from chi4_two_nat]
    rw [zero_mul, sub_zero, inv_one, mul_one]
    rw [cpow_neg_two_mul]
    have hxlt : ‖((2 : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
    have hne : (1 : ℂ) - ((2 : ℕ) : ℂ) ^ (-s) ≠ 0 := one_sub_x_ne_zero hxlt
    have hsq : (1 : ℂ) - (((2 : ℕ) : ℂ) ^ (-s)) ^ 2 =
        (1 - ((2 : ℕ) : ℂ) ^ (-s)) * (1 + ((2 : ℕ) : ℂ) ^ (-s)) := by ring
    rw [hsq]
    field_simp [hne]
  have hrest :
      (∏ p ∈ P \ {2}, ((1 - (p : ℂ) ^ (-s))⁻¹ *
          (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹ *
          (1 - (p : ℂ) ^ (-(2 * s))))) =
        ∏ p ∈ P \ {2}, (∑' e : ℕ, f s (p ^ e)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : p ∈ P := (Finset.mem_sdiff.1 hp).1
    have hpne : p ≠ 2 := by
      have := (Finset.mem_sdiff.1 hp).2
      simpa using this
    have hpp : p.Prime := hP p hp2
    have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hpp).resolve_left hpne
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hxlt : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hpp hs
    have hne1 : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := one_sub_x_ne_zero hxlt
    have hne2 : (1 : ℂ) + (p : ℂ) ^ (-s) ≠ 0 := one_add_x_ne_zero hxlt
    have hsq : (1 : ℂ) - ((p : ℂ) ^ (-s)) ^ 2 =
        (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by ring
    rcases hmod with h1 | h3
    · rw [chi4_one_of_mod_four h1]
      have hLp : (∑' e : ℕ, f s (p ^ e)) =
          (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) :=
        local_one_mod_four hpp h1 hs
      rw [hLp, cpow_neg_two_mul, hsq]
      field_simp [hne1]
    · rw [chi4_three_of_mod_four h3]
      have hLp : (∑' e : ℕ, f s (p ^ e)) = 1 :=
        local_three_mod_four hpp (by omega) s
      rw [hLp, cpow_neg_two_mul, hsq]
      field_simp [hne1, hne2]
      ring
  have hprod :
      (∏ p ∈ P, ((1 - (p : ℂ) ^ (-s))⁻¹ *
          (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹ *
          (1 - (p : ℂ) ^ (-(2 * s))))) =
        (1 + (2 : ℂ) ^ (-s)) * (∏ p ∈ P, (∑' e : ℕ, f s (p ^ e))) := by
    rw [Finset.prod_eq_mul_prod_diff_singleton h2
          (fun p => (1 - (p : ℂ) ^ (-s))⁻¹ *
            (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹ *
            (1 - (p : ℂ) ^ (-(2 * s)))),
        Finset.prod_eq_mul_prod_diff_singleton h2 (fun p => ∑' e : ℕ, f s (p ^ e))]
    rw [h2term, hrest]
    have hL2 : (∑' e : ℕ, f s (2 ^ e)) = 1 := local_two s
    rw [hL2]
    ring
  have hprodABC :
      (∏ p ∈ P, ((1 - (p : ℂ) ^ (-s))⁻¹ *
          (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹ *
          (1 - (p : ℂ) ^ (-(2 * s))))) =
        (∏ p ∈ P, (1 - (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - (p : ℂ) ^ (-(2 * s)))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
  have hx2ne : (1 : ℂ) + ((2 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    exact one_add_x_ne_zero (norm_prime_cpow_neg_lt_one Nat.prime_two hs)
  have key := hprod
  rw [hprodABC] at key
  have hgoal : (∏ p ∈ P, (∑' e : ℕ, f s (p ^ e))) =
      (∏ p ∈ P, (1 - (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹) *
        (∏ p ∈ P, (1 - (p : ℂ) ^ (-(2 * s)))) *
        (1 + (2 : ℂ) ^ (-s))⁻¹ := by
    rw [key]
    have hxne : (1 : ℂ) + (2 : ℂ) ^ (-s) ≠ 0 := by simpa using hx2ne
    field_simp [hxne]
  exact hgoal

end BerggrenZeta
