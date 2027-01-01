import BerggrenZeta.FiniteProduct
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Closed form for the Berggren Dirichlet series

Main result: for `Re s > 1`,
`∑' n, g n * n^(-s) = ζ(s) L(s,χ₄) / ((1 + 2^{-s}) ζ(2s))`.

This is `2 * Z(s) + 1` in the notation of the research notes.
-/

namespace BerggrenZeta

open Complex Filter Topology
open scoped ArithmeticFunction

/-- The Berggren Dirichlet series `T(s) = ∑' n, g n * n^{-s}` in closed form. -/
theorem berggren_closed_form {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, f s n) =
      riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
        ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)) := by
  have h2s : (1 : ℝ) < (2 * s).re := by
    have : (2 * s).re = 2 * s.re := by simp
    linarith
  have hxlt : ‖(2 : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one Nat.prime_two hs
  have hxne : (1 : ℂ) + (2 : ℂ) ^ (-s) ≠ 0 := one_add_x_ne_zero hxlt
  have hζ2ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s
  let LA : ℕ → ℂ := fun N => ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-s))⁻¹
  let LB : ℕ → ℂ := fun N =>
    ∏ p ∈ Nat.primesBelow N, (1 - chi4 (p : ZMod 4) * (p : ℂ) ^ (-s))⁻¹
  let LC : ℕ → ℂ := fun N => ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(2 * s)))
  let LL : ℕ → ℂ := fun N => ∏ p ∈ Nat.primesBelow N, (∑' e : ℕ, f s (p ^ e))
  have hL : Tendsto LL atTop (𝓝 (∑' n : ℕ, f s n)) := by
    simpa [LL] using eulerProduct_f hs
  have hA : Tendsto LA atTop (𝓝 (riemannZeta s)) := by
    simpa [LA] using (riemannZeta_eulerProduct (s := s) hs)
  have hB : Tendsto LB atTop (𝓝 (LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s)) := by
    have h := DirichletCharacter.LSeries_eulerProduct (s := s) (N := 4) chi4 hs
    simpa [LB] using h
  have hLC_eq : (fun N : ℕ =>
      (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹)⁻¹) = LC := by
    funext N
    simp only [LC]
    rw [Finset.prod_inv_distrib, inv_inv]
  have hC : Tendsto LC atTop (𝓝 (riemannZeta (2 * s))⁻¹) := by
    have hzeta : Tendsto (fun N : ℕ =>
        ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) atTop
        (𝓝 (riemannZeta (2 * s))) := riemannZeta_eulerProduct (s := 2 * s) h2s
    have hinv := hzeta.inv₀ hζ2ne
    rw [hLC_eq] at hinv
    exact hinv
  have hR : Tendsto (fun N : ℕ => LA N * LB N * LC N * (1 + (2 : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s *
        (riemannZeta (2 * s))⁻¹ * (1 + (2 : ℂ) ^ (-s))⁻¹)) := by
    exact ((hA.mul hB).mul hC).mul_const _
  have hR' : Tendsto (fun N : ℕ => LA N * LB N * LC N * (1 + (2 : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
        ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)))) := by
    have heq : riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s *
          (riemannZeta (2 * s))⁻¹ * (1 + (2 : ℂ) ^ (-s))⁻¹ =
        riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
          ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)) := by
      field_simp [hxne, hζ2ne]
    rw [← heq]
    exact hR
  have hev : LL =ᶠ[atTop] (fun N : ℕ => LA N * LB N * LC N * (1 + (2 : ℂ) ^ (-s))⁻¹) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hP : ∀ p ∈ Nat.primesBelow N, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
    have h2mem : 2 ∈ Nat.primesBelow N :=
      Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    have h := finite_product_identity hs (Nat.primesBelow N) hP h2mem
    simpa [LL, LA, LB, LC] using h
  have hL' : Tendsto LL atTop (𝓝 (riemannZeta s *
      LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
        ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)))) :=
    hR'.congr' hev.symm
  exact tendsto_nhds_unique hL hL'

end BerggrenZeta
