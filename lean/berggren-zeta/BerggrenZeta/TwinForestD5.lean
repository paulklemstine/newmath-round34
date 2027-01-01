import Mathlib

/-!
# D = 5 two-class model: finite-group Fourier identity

The Round-25 audit of `Q_5(a,b,c) = a^2 + 5b^2 - c^2` showed that the two
ideal classes of `Q(sqrt(-5))` do **not** form two disconnected geometric trees:
all primitive solutions form one connected signed orthogonal-orthogonal graph,
and the untwisted total `S_5(s)` is a single Euler product with discriminant
`-20`.  What is true is the finite class-group Fourier identity: if primitive
solutions are labelled by their ideal class in `G = Z/2`, then the class-labelled
difference `T_1 - T_g` equals `sum wt * chi_g(class)`, where `chi_g` is the
non-principal character of `G`.  At the Euler-factor level this is the formal
local identity `(1 - X^2)/(1 - X)^2 = (1 + X)/(1 - X)` and its character twist
`(1 - X^2)/(1 + X)^2`.

This file records the exact finite-group algebra (no analytic `L`-function
continuation or Euler-product convergence is claimed; those remain classical
analytic inputs).
-/

namespace BerggrenZeta.TwinForestD5

open Finset

/-- The class group of `Z[sqrt(-5)]` has order 2. -/
abbrev ClassGroup5 := ZMod 2

/-- The nontrivial real character of the two-element class group. -/
def genusChar (g : ClassGroup5) : ℚ :=
  if g = 0 then 1 else -1

@[simp] lemma genusChar_zero : genusChar 0 = 1 := rfl
@[simp] lemma genusChar_one : genusChar 1 = -1 := by
  norm_num [genusChar]
lemma genusChar_neg_one : genusChar (-1) = -1 := by
  norm_num [genusChar]

lemma genusChar_values (g : ClassGroup5) : g = 0 ∨ g = 1 := by
  fin_cases g <;> simp

lemma genusChar_sq (g : ClassGroup5) : genusChar g * genusChar g = 1 := by
  rcases genusChar_values g with rfl | rfl <;> norm_num [genusChar]

/-- Orthogonality of the two characters of `G = Z/2`. -/
lemma char_orthogonal (g : ClassGroup5) :
    (1 : ℚ) + genusChar g = if g = 0 then 2 else 0 := by
  rcases genusChar_values g with rfl | rfl <;> norm_num [genusChar]

/-- Exact finite class-group Fourier identity for the class-labelled difference.
`cl a = 0` labels the principal class and `cl a = 1` the non-principal class. -/
lemma classDifference_eq_weighted_char {α : Type*} (s : Finset α) (wt : α → ℚ)
    (cl : α → ClassGroup5) :
    (∑ a ∈ s.filter (fun a => cl a = 0), wt a) -
      (∑ a ∈ s.filter (fun a => cl a = 1), wt a) =
    ∑ a ∈ s, wt a * genusChar (cl a) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rcases genusChar_values (cl a) with h | h
  · simp [h, genusChar]
  · simp [h, genusChar]

/-- The class-labelled sum is the sum of the two class series. -/
lemma classDifference_plus_total {α : Type*} (s : Finset α) (wt : α → ℚ)
    (cl : α → ClassGroup5) :
    (∑ a ∈ s.filter (fun a => cl a = 0), wt a) +
      (∑ a ∈ s.filter (fun a => cl a = 1), wt a) =
    ∑ a ∈ s, wt a := by
  classical
  have hpartition : s.filter (fun a => cl a = 0) ∪
      s.filter (fun a => cl a = 1) = s := by
    ext a
    by_cases ha : a ∈ s <;> simp [ha]
    rcases genusChar_values (cl a) with h | h <;> simp [h]
  have hdisj : Disjoint (s.filter (fun a => cl a = 0))
      (s.filter (fun a => cl a = 1)) := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    simp only [Finset.mem_filter] at ha0 ha1
    rw [ha0.2] at ha1
    norm_num at ha1
  rw [← Finset.sum_union hdisj, hpartition]

/-- Local coefficient formula for the split-prime factor
`(1 - X^2)/(1 - aX)^2 = 1 + sum_{n>=1} 2 a^n X^n` when `a^2 = 1`. -/
def localCoeff (a : ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 1 else 2 * a ^ n

lemma localCoeff_pos (a : ℚ) {n : ℕ} (hn : 0 < n) :
    localCoeff a n = 2 * a ^ n := by
  simp [localCoeff, Nat.ne_of_gt hn]

lemma localCoeff_zero (a : ℚ) : localCoeff a 0 = 1 := rfl

lemma localCoeff_one (a : ℚ) : localCoeff a 1 = 2 * a := by
  simp [localCoeff]

/-- Coefficient identity after multiplying by `(1 - X^2)`:
`(n+1)a^n - (n-1)a^{n-2} = 2a^n` for `n >= 2` and `a^2 = 1`. -/
lemma local_factor_identity {a : ℚ} (ha : a * a = 1) {n : ℕ} (hn : 2 ≤ n) :
    (n + 1 : ℚ) * a ^ n - (n - 1 : ℚ) * a ^ (n - 2) = localCoeff a n := by
  have hn0 : n ≠ 0 := by omega
  have hpow : a ^ n = a ^ (n - 2) * (a * a) := by
    have h := pow_add a (n - 2) 2
    have hn' : n - 2 + 2 = n := by omega
    rw [hn'] at h
    simpa [pow_two] using h
  rw [localCoeff, if_neg hn0, hpow, ha]
  ring

end BerggrenZeta.TwinForestD5
