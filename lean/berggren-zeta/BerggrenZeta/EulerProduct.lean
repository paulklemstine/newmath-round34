import BerggrenZeta.Summability
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Euler product for the Berggren series

We prove that for `Re s > 1`, the Dirichlet series `∑' n, g n * n^(-s)` has the
Euler product with local factors
* `1` at `p = 2` and at primes `p ≡ 3 (mod 4)`;
* `(1 + p^{-s}) / (1 - p^{-s})` at primes `p ≡ 1 (mod 4)`.
-/

namespace BerggrenZeta

open Complex Filter Topology
open scoped ArithmeticFunction

/-- The summand `g n * n^{-s}` of the Berggren Dirichlet series. -/
noncomputable def f (s : ℂ) (n : ℕ) : ℂ := g n * (n : ℂ) ^ (-s)

lemma f_zero (s : ℂ) : f s 0 = 0 := by
  simp [f, g_zero]

lemma f_one (s : ℂ) : f s 1 = 1 := by
  simp [f, g_one]

lemma f_mul_of_coprime (s : ℂ) {m n : ℕ} (h : Nat.Coprime m n) :
    f s (m * n) = f s m * f s n := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).1 h
    subst hn
    simp [f_zero]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).1 h
    subst hm1
    simp [f_zero]
  unfold f
  rw [g_mul_of_coprime h]
  have hcast : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    rw [Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow m n (-s)
  rw [hcast]
  ring

lemma summable_norm_f {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖f s n‖) := by
  simpa [f] using summable_norm_g_mul hs

/-- The Euler product step: finite products of local factors converge to the
Berggren Dirichlet series. -/
theorem eulerProduct_f {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, ∑' e : ℕ, f s (p ^ e))
      atTop (𝓝 (∑' n : ℕ, f s n)) := by
  refine EulerProduct.eulerProduct (f := f s) (f_one s) (fun {m n} h => f_mul_of_coprime s h)
    (summable_norm_f hs) (f_zero s)

/-- For a prime `p`, the norm of `p^{-s}` is `< 1` when `Re s > 1`. -/
lemma norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < p := hp.pos
  rw [Complex.norm_natCast_cpow_of_pos hpos (-s)]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)

/-- `(p^e)^{-s} = (p^{-s})^e`. -/
lemma cpow_pow_nat (p e : ℕ) (s : ℂ) :
    ((p ^ e : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e := by
  rw [Nat.cast_pow]
  rw [← Complex.natCast_cpow_natCast_mul p e (-s)]
  exact Complex.cpow_nat_mul (p : ℂ) e (-s)

/-- Local factor at `p = 2`: all positive powers have `g = 0`. -/
lemma local_two (s : ℂ) : ∑' e : ℕ, f s (2 ^ e) = 1 := by
  rw [tsum_eq_single 0]
  · simp [f_one]
  · intro e he
    have hp2 : (2 : ℕ).Prime := Nat.prime_two
    have hg := g_prime_pow 2 hp2 e
    rw [if_neg he] at hg
    have h4 : ¬ (2 % 4 = 1) := by decide
    rw [if_neg h4] at hg
    simp [f, hg]

/-- Local factor at primes `p ≡ 1 (mod 4)`: `(1 + p^{-s})/(1 - p^{-s})`. -/
lemma local_one_mod_four {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {s : ℂ} (hs : 1 < s.re) :
    ∑' e : ℕ, f s (p ^ e) = (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) := by
  set x : ℂ := (p : ℂ) ^ (-s) with hx
  have hxlt : ‖x‖ < 1 := norm_prime_cpow_neg_lt_one hp hs
  have hsum_norm : Summable (fun e : ℕ => ‖f s (p ^ e)‖) :=
    (summable_norm_f hs).comp_injective (Nat.pow_right_injective hp.two_le)
  have hsum : Summable (fun e : ℕ => f s (p ^ e)) := summable_norm_iff.mp hsum_norm
  have hshift : ∀ b : ℕ, f s (p ^ (b + 1)) = 2 * x * x ^ b := by
    intro b
    rw [f, g_prime_pow p hp (b + 1), if_neg (Nat.succ_ne_zero b), if_pos h4, cpow_pow_nat]
    rw [pow_succ]
    ring
  have hgeom : Summable (fun e : ℕ => x ^ e) := summable_geometric_of_norm_lt_one hxlt
  have hxne : (1 : ℂ) - x ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this, norm_one] at hxlt
    exact lt_irrefl _ hxlt
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, f_one]
  have hshift' : (fun b : ℕ => f s (p ^ (b + 1))) = (fun b : ℕ => 2 * x * x ^ b) := funext hshift
  rw [hshift', tsum_mul_left, tsum_geometric_of_norm_lt_one hxlt]
  field_simp [hxne]
  ring

/-- Local factor at primes `p ≡ 3 (mod 4)`: `1`. -/
lemma local_three_mod_four {p : ℕ} (hp : p.Prime) (h4 : p % 4 ≠ 1) (s : ℂ) :
    ∑' e : ℕ, f s (p ^ e) = 1 := by
  rw [tsum_eq_single 0]
  · simp [f_one]
  · intro e he
    have hg := g_prime_pow p hp e
    rw [if_neg he, if_neg h4] at hg
    simp [f, hg]

end BerggrenZeta
