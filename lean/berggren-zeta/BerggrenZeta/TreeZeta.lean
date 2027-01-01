import BerggrenZeta.ClosedForm

/-!
# The arithmetic form of the Berggren tree zeta function

The Dirichlet series of the Berggren tree is `Z(s) = Σ_{words} c(w)^{-s}`.
At the arithmetic level, its coefficients are `a(n) = 2^{ω(n) - 1}` for admissible
`n > 1` (all prime factors `≡ 1 mod 4`) and `0` otherwise; with `g(n) = 2^{ω(n)}`
we have `g(1) = 1` and `2 Z(s) + 1 = ∑' n, g(n) n^{-s}`.
We define `Zarith` here so that the closed form has exactly the tree-zeta shape.

The combinatorial identification `Z(s) = Zarith s` (that `g(n)/2` really counts
primitive Pythagorean triples with hypotenuse `n`) is not formalized here.
-/

namespace BerggrenZeta

open Complex
open scoped ArithmeticFunction

/-- The arithmetic form of the tree zeta function: `(T(s) − 1)/2`, where
`T(s) = ∑' n, g n * n^{-s}`. -/
noncomputable def Zarith (s : ℂ) : ℂ := ((∑' n : ℕ, f s n) - 1) / 2

lemma two_mul_Zarith_add_one (s : ℂ) : 2 * Zarith s + 1 = ∑' n : ℕ, f s n := by
  simp only [Zarith]
  ring

/-- Closed form of `Zarith` for `Re s > 1`. -/
theorem Zarith_closed_form {s : ℂ} (hs : 1 < s.re) :
    Zarith s = ((riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
      ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s)) - 1) / 2) := by
  simp only [Zarith, berggren_closed_form hs]

end BerggrenZeta
