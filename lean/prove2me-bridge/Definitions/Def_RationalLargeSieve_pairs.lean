-- Prove2me bridge: copied verbatim from the Prove2me platform definition
-- RationalLargeSieve_pairs (theorem_id 969b41f9-d153-51f5-a050-9e1e36e98ba0)
-- https://prove2.me/api/v1/theorems/969b41f9-d153-51f5-a050-9e1e36e98ba0
-- source: E. Glazer (with GPT-6.3 Astra), Prime gaps of at most 158 under a hybrid sieve estimate, v2.0.0, https://github.com/elliotglazer/astra-6-3-math, Appendix D (A large sieve for reduced fractions), Section D.1 (the bracket [a,b]), Section D.2 (quotient of two rows, equation (rat:detect)), Section D.4 (the series B_J(s) in (rat:local)).
import Mathlib

/-!
Kernels, quotient characters and detectors for the pair decomposition in the hybrid large sieve
for reduced fractions. Source: E. Glazer (with GPT-6.3 Astra), Prime gaps of at most 158 under a
hybrid sieve estimate, v2.0.0, Appendix D, Sections D.1, D.2 and D.4; method of M. P. Young,
Acta Arith. 214 (2024), 39-88. Only the Lean text is new.
-/

namespace RationalLargeSieve
open Complex DirichletCharacter
open scoped ComplexConjugate

/-- The kernel `[a,b]_{ψ,t} = ψ(a) conj(ψ(b)) (a/b)^{it}`. -/
noncomputable def bracket {n : ℕ} (ψ : DirichletCharacter ℂ n) (t : ℝ) (a b : ℕ) : ℂ :=
  ψ (a : ZMod n) * conj (ψ (b : ZMod n)) * ((a : ℂ) / (b : ℂ)) ^ ((t : ℂ) * I)

/-- The quotient character of two rows, at the common level `q₁ q₂ k`. -/
noncomputable def pairChar {q₁ q₂ k : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (θ₁ : DirichletCharacter ℂ k)
    (χ₂ : DirichletCharacter ℂ q₂) (θ₂ : DirichletCharacter ℂ k) :
    DirichletCharacter ℂ (q₁ * q₂ * k) :=
  changeLevel (Dvd.intro _ (mul_assoc q₁ q₂ k).symm) χ₁ * changeLevel (Dvd.intro_left _ rfl) θ₁ *
    (changeLevel (Dvd.intro_left q₁ rfl |>.mul_right k) χ₂ * changeLevel (Dvd.intro_left _ rfl) θ₂)⁻¹

/-- The kernel `G` of reduction `(ℤ/n)ˣ → (ℤ/e)ˣ`, as a finset. -/
noncomputable def redKer (n e : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  Finset.univ.filter fun u => ((u : ZMod n).cast : ZMod e) = 1

/-- The average of `ψ` over the kernel of reduction to level `e`. -/
noncomputable def kerAvg {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n) (e : ℕ) : ℂ :=
  (∑ u ∈ redKer n e, ψ (u : ZMod n)) / (redKer n e).card

/-- The term of the double series over pairs. -/
noncomputable def pairTerm {m : ℕ} (ψ : DirichletCharacter ℂ m) (s : ℂ) (τ : ℝ)
    (x : ℕ × ℕ) : ℂ :=
  LSeries.term (fun n => ψ n) (s - τ * I) x.1 * LSeries.term (fun n => ψ⁻¹ n) (s + τ * I) x.2

end RationalLargeSieve
