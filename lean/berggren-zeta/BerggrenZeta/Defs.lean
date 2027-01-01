import Mathlib

/-!
# The Berggren arithmetic function

We define the multiplicative function `g` attached to the Berggren tree:
`g n = 2 ^ (number of distinct prime factors of n)` if every prime factor of `n`
is `≡ 1 (mod 4)`, and `g n = 0` otherwise.  Its Dirichlet series at `s` is
`∑' n, g n * n^(-s)`, which equals `2 * Z(s) + 1` where `Z` is the Berggren tree
zeta function (see `results/berggren-zeta-closed-form.md`).
-/

namespace BerggrenZeta

open Complex

/-- The nontrivial quadratic Dirichlet character mod 4, with values in `ℂ`. -/
noncomputable def chi4 : DirichletCharacter ℂ 4 :=
  (ZMod.χ₄).ringHomComp (Int.castRingHom ℂ)

lemma chi4_apply_nat (n : ℕ) :
    chi4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  simp [chi4, MulChar.ringHomComp]

lemma chi4_nat_eq (n : ℕ) :
    chi4 (n : ZMod 4) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [chi4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- Admissible numbers: nonzero integers all of whose prime factors are `≡ 1 (mod 4)`. -/
def admissible (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 = 1

instance (n : ℕ) : Decidable (admissible n) := by
  unfold admissible; infer_instance

/-- The coefficient function `g` on the nose. -/
noncomputable def g (n : ℕ) : ℂ :=
  if admissible n then (2 : ℂ) ^ n.primeFactors.card else 0

lemma g_apply (n : ℕ) :
    g n = if admissible n then (2 : ℂ) ^ n.primeFactors.card else 0 := rfl

lemma admissible_one : admissible 1 := by
  simp [admissible]

lemma admissible_zero : ¬ admissible 0 := by
  simp [admissible]

lemma g_zero : g 0 = 0 := by
  simp [g_apply, admissible]

lemma g_one : g 1 = 1 := by
  simp [g_apply, admissible_one]

lemma primeFactors_subset_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.primeFactors ⊆ n.primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, dvd_trans hp.2.1 h, hn⟩

lemma admissible_of_dvd {m n : ℕ} (hn : n ≠ 0) (hadm : admissible n) (h : m ∣ n) (hm : m ≠ 0) :
    admissible m := by
  refine ⟨hm, fun p hp => hadm.2 p (primeFactors_subset_of_dvd hn h hp)⟩

lemma primeFactors_eq_empty_iff {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors = ∅ ↔ n = 1 := by
  constructor
  · intro h
    by_contra h1
    have : n ≠ 1 := h1
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd h1
    have : p ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp.1, hp.2, hn⟩
    simp [h] at this
  · rintro rfl; simp

lemma admissible_mul_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    admissible (m * n) ↔ admissible m ∧ admissible n := by
  constructor
  · intro h
    have hmul : m * n ≠ 0 := mul_ne_zero hm hn
    constructor
    · refine ⟨hm, fun p hp => h.2 p ?_⟩
      rw [Nat.primeFactors_mul hm hn]
      exact Finset.mem_union_left _ hp
    · refine ⟨hn, fun p hp => h.2 p ?_⟩
      rw [Nat.primeFactors_mul hm hn]
      exact Finset.mem_union_right _ hp
  · rintro ⟨⟨hm0, hm'⟩, ⟨hn0, hn'⟩⟩
    refine ⟨mul_ne_zero hm0 hn0, fun p hp => ?_⟩
    rw [Nat.primeFactors_mul hm0 hn0] at hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hm' p hp
    · exact hn' p hp

lemma g_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) : g (m * n) = g m * g n := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hn : n = 1 := by
      exact (Nat.coprime_zero_left n).1 hcop
    subst hn; simp [g_zero, g_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have hm1 : m = 1 := by
      exact (Nat.coprime_zero_right m).1 hcop
    subst hm1; simp [g_zero, g_one]
  have hmul : m * n ≠ 0 := mul_ne_zero hm hn
  rw [g_apply, g_apply, g_apply]
  by_cases hadm : admissible (m * n)
  · rw [if_pos hadm]
    have hpair := (admissible_mul_iff hm hn).1 hadm
    rw [if_pos hpair.1, if_pos hpair.2]
    have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
    have hcard : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
      rw [Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint hdisj]
    rw [hcard, pow_add]
  · rw [if_neg hadm]
    have hnot : ¬ (admissible m ∧ admissible n) := fun h => hadm ((admissible_mul_iff hm hn).2 h)
    by_cases hm' : admissible m
    · have hn' : ¬ admissible n := fun hn' => hnot ⟨hm', hn'⟩
      rw [if_pos hm', if_neg hn', mul_zero]
    · rw [if_neg hm', zero_mul]

lemma g_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, g (p ^ e) =
      if e = 0 then 1 else if p % 4 = 1 then 2 else 0 := by
  intro e
  rcases eq_or_ne e 0 with rfl | he
  · simp [g_one]
  · rw [g_apply]
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp0
    have hpf : (p ^ e).primeFactors = {p} := by
      rw [Nat.primeFactors_pow p he, hp.primeFactors]
    by_cases h4 : p % 4 = 1
    · have hadm : admissible (p ^ e) := by
        refine ⟨hpe0, fun q hq => ?_⟩
        rw [hpf, Finset.mem_singleton] at hq
        subst hq
        exact h4
      rw [if_neg he, if_pos h4, if_pos hadm, hpf, Finset.card_singleton]
      norm_num
    · have hnot : ¬ admissible (p ^ e) := by
        intro h
        have : p ∈ (p ^ e).primeFactors := by rw [hpf]; simp
        exact h4 (h.2 p this)
      rw [if_neg he, if_neg h4, if_neg hnot]

end BerggrenZeta
