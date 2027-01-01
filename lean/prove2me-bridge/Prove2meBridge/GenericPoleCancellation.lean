import Mathlib
import Prove2meBridge.BinaryQuadraticForm
import Prove2meBridge.BinaryQuadraticFormCard_automorphs
import Prove2meBridge.BinaryQuadraticFormExistsUnique_reduced_and_finite

/-!
# Generic finite cyclic character orthogonality and pole-residue cancellation

This module sits on top of the Prove2me bridge files
`Prove2meBridge/BinaryQuadraticForm.lean`,
`Prove2meBridge/BinaryQuadraticFormCard_automorphs.lean` and
`Prove2meBridge/BinaryQuadraticFormExistsUnique_reduced_and_finite.lean`
(the platform `RamanujanPetersson.Hurwitz.BQF` binary quadratic form API).

It formalizes the finite-group algebra behind the class-number forests of
imaginary quadratic orders of class number `h = 2, 3, 5, 7`:

1. `character_orthogonality`: for every finite cyclic group
   `C_n = Multiplicative (ZMod n)` and every nontrivial character
   `χ : C_n →* ℂˣ`, `∑_{g ∈ C_n} (χ g : ℂ) = 0`, hence multiplying by a
   common pole residue `R` gives `(∑ χ(g)) * R = 0`.  This is proved from
   Mathlib's `sum_hom_units_eq_zero`.
2. `cyclic_character_sum_zero`: the concrete additive character
   `ψ_{n}(k) = exp(2πik/n)` on `ZMod n` (`AddChar.zmodChar`) is nontrivial
   for nonzero `j`, and `∑_{k ∈ ZMod n} ψ_n(k*j) = 0`
   (`AddChar.sum_mulShift`).
3. `odd_cosine_combination`: for odd `n = 2m+1` and `n ∤ j`, the real
   cosine combination `1 + 2∑_{r=1}^m cos(2πjr/n) = 0`.  It is proved from
   the geometric sum for the primitive `n`-th root of unity
   `ζ_n = exp(2πi/n)` and the pairing `cos((n-r)θ) = cos(rθ)`.
4. `CyclicFormModel`: a finite cyclic model carrying a negative discriminant
   `Δ < 0`, an order `n ≥ 2`, and a finite set of reduced primitive integral
   binary quadratic forms of discriminant `Δ`.  The main theorem
   `model_character_orthogonality` applies (1) to every nontrivial character
   of its class group `C_n`, and `model_odd_cosine_pole_cancellation` applies
   (3) to the common residue `R` of its class series.
5. Five concrete models `modelD5`, `modelD23`, `modelD31`, `modelD47`,
   `modelD71` (discriminants `-20, -23, -31, -47, -71`, class numbers
   `2, 3, 3, 5, 7`) and corollaries
   `D5_character_pole_cancellation`, ..., `D71_character_pole_cancellation`,
   `D23_cosine_pole_cancellation`, ..., `D71_cosine_pole_cancellation`.

Honest scope: this is a finite-group/algebraic statement about characters and
coefficient sums.  It is **not** an analytic zeta-function proof: convergence
of the Epstein series, the value `2π/√|Δ|` of the residue, the identification
of the combinations with weight-one newforms, and any modularity statement are
not formalized here.
-/

namespace GenericPoleCancellation

open scoped BigOperators
open RamanujanPetersson.Hurwitz

/-! ## General character orthogonality -/

/-- **General finite-group character orthogonality.**  For any finite group
`G` (in particular the cyclic group `C_n = Multiplicative (ZMod n)`) and any
nontrivial character `χ : G →* ℂˣ`, the sum of the character values vanishes. -/
theorem character_sum_zero {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) :
    (∑ g : G, (χ g : ℂ)) = 0 := by
  have hχ' : (Units.coeHom ℂ).comp χ ≠ 1 := by
    intro h
    apply hχ
    ext g
    have hg := congrArg (fun f : G →* ℂ => f g) h
    simpa using hg
  simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) hχ'

/-- Pole-residue form: if every ideal-class series shares a common residue
`R`, then any nontrivial character combination cancels it. -/
theorem character_orthogonality (n : ℕ) [NeZero n] (_hn : 2 ≤ n)
    (χ : Multiplicative (ZMod n) →* ℂˣ) (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod n), (χ g : ℂ)) * R = 0 := by
  have hsum := character_sum_zero χ hχ
  rw [hsum, zero_mul]

/-! ## Concrete additive characters on `ZMod n` -/

/-- The primitive `n`-th root of unity `ζ_n = exp(2πi/n)`. -/
noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

lemma rootOfUnity_isPrimitiveRoot (n : ℕ) (hn : 0 < n) :
    IsPrimitiveRoot (rootOfUnity n) n := by
  simpa [rootOfUnity] using Complex.isPrimitiveRoot_exp n hn.ne'

lemma rootOfUnity_pow_eq_one (n : ℕ) (hn : 0 < n) : rootOfUnity n ^ n = 1 :=
  (rootOfUnity_isPrimitiveRoot n hn).pow_eq_one

/-- The standard additive character `ψ_n(k) = ζ_n^k` on `C_n = ZMod n`. -/
noncomputable def cyclicCharacter (n : ℕ) [NeZero n] : AddChar (ZMod n) ℂ :=
  AddChar.zmodChar n (rootOfUnity_pow_eq_one n (NeZero.pos n))

lemma cyclicCharacter_primitive (n : ℕ) [NeZero n] :
    (cyclicCharacter n).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root n
    (rootOfUnity_isPrimitiveRoot n (NeZero.pos n))

@[simp] lemma cyclicCharacter_apply (n : ℕ) [NeZero n] (k : ZMod n) :
    cyclicCharacter n k = rootOfUnity n ^ k.val := rfl

/-- Nontrivial charactaer orthogonality on `ZMod n`:
`∑_{k ∈ ZMod n} ψ_n(k*j) = 0` for `j ≠ 0`. -/
theorem cyclic_character_sum_zero (n : ℕ) [NeZero n] (j : ZMod n) (hj : j ≠ 0) :
    (∑ k : ZMod n, cyclicCharacter n (k * j)) = 0 := by
  have h := AddChar.sum_mulShift (R := ZMod n) (R' := ℂ) j (cyclicCharacter_primitive n)
  simpa [hj] using h

/-- Real part of a power of `ζ_n`: `Re(ζ_n^m) = cos(2πm/n)`. -/
lemma rootOfUnity_pow_re (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (rootOfUnity n ^ m).re =
      Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) := by
  have hnC : ((n : ℂ) ≠ 0) := by exact_mod_cast hn.ne'
  have hx : rootOfUnity n ^ m =
      Complex.exp (((2 * Real.pi * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold rootOfUnity
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hx, Complex.exp_ofReal_mul_I_re]

lemma re_cyclicCharacter (n : ℕ) [NeZero n] (k : ZMod n) :
    (cyclicCharacter n k).re =
      Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  change (rootOfUnity n ^ k.val).re = _
  exact rootOfUnity_pow_re n (NeZero.pos n) k.val

/-- Real-part orthogonality on `ZMod n`: the sum of the cosine values of the
nontrivial character vanishes. -/
theorem cyclic_cos_sum_zero (n : ℕ) [NeZero n] (j : ZMod n) (hj : j ≠ 0) :
    (∑ k : ZMod n,
      Real.cos (2 * Real.pi * ((k * j).val : ℝ) / (n : ℝ))) = 0 := by
  have h := congrArg Complex.re (cyclic_character_sum_zero n j hj)
  simp only [Complex.re_sum, Complex.zero_re] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  exact (re_cyclicCharacter n (k * j)).symm

/-! ## The odd-order real cosine combination -/

/-- Geometric-sum form: for `n > 0` and `n ∤ j`,
`∑_{k=0}^{n-1} cos(2πjk/n) = 0`. -/
theorem cos_range_sum_zero (n j : ℕ) (hn : 0 < n) (hj : j % n ≠ 0) :
    (∑ k ∈ Finset.range n,
      Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ))) = 0 := by
  have hζ := rootOfUnity_isPrimitiveRoot n hn
  have hpow : (rootOfUnity n ^ j) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, rootOfUnity_pow_eq_one n hn, one_pow]
  have hne : rootOfUnity n ^ j ≠ 1 := by
    intro h
    have hdiv : n ∣ j := (hζ.pow_eq_one_iff_dvd j).mp h
    exact hj (Nat.mod_eq_zero_of_dvd hdiv)
  have hgeom : (∑ k ∈ Finset.range n, (rootOfUnity n ^ j) ^ k) = 0 := by
    rw [geom_sum_eq hne n, hpow, sub_self, zero_div]
  have hre := congrArg Complex.re hgeom
  simp only [Complex.re_sum, Complex.zero_re] at hre
  rw [← hre]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pow_mul, rootOfUnity_pow_re n hn]
  congr 1
  push_cast
  ring

/-- Pairing identity for the real cosine combination: for `n = 2m+1`,
`1 + 2∑_{r=1}^m cos(2πjr/n) = 0` whenever `n ∤ j`. -/
theorem odd_cosine_combination (m j : ℕ) (hj : j % (2 * m + 1) ≠ 0) :
    (1 : ℝ) + 2 * (∑ r ∈ Finset.range m,
      Real.cos (2 * Real.pi * (j : ℝ) * ((r + 1 : ℕ) : ℝ) /
        ((2 * m + 1 : ℕ) : ℝ))) = 0 := by
  let n : ℕ := 2 * m + 1
  let f : ℕ → ℝ := fun k =>
    Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ))
  have hnpos : 0 < n := by dsimp [n]; omega
  have hsum0 : (∑ k ∈ Finset.range n, f k) = 0 :=
    cos_range_sum_zero n j hnpos (by simpa [n] using hj)
  have htail : (∑ k ∈ Finset.range m, f (m + 1 + k)) =
      ∑ r ∈ Finset.range m, f (r + 1) := by
    have hstep : ∀ k ∈ Finset.range m, f (m + 1 + k) = f (m - k) := by
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      have hcosarg : 2 * Real.pi * (j : ℝ) * ((m + 1 + k : ℕ) : ℝ) / (n : ℝ) =
          (j : ℝ) * (2 * Real.pi) -
            2 * Real.pi * (j : ℝ) * ((m - k : ℕ) : ℝ) / (n : ℝ) := by
        have hnat : (m + 1 + k) + (m - k) = n := by dsimp [n]; omega
        have hcast : ((m + 1 + k : ℕ) : ℝ) + ((m - k : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hnat
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
        field_simp
        nlinarith
      dsimp [f]
      rw [hcosarg, Real.cos_nat_mul_two_pi_sub]
    rw [Finset.sum_congr rfl hstep]
    -- `∑ k ∈ range m, f (m - k) = ∑ r ∈ range m, f (r + 1)`
    calc
      (∑ k ∈ Finset.range m, f (m - k))
          = ∑ k ∈ Finset.range m, f (m - 1 - k + 1) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hklt : k < m := Finset.mem_range.mp hk
              have hsub : m - 1 - k + 1 = m - k := by omega
              rw [hsub]
      _ = ∑ k ∈ Finset.range m, f (k + 1) :=
              Finset.sum_range_reflect (fun k => f (k + 1)) m
  have hsplit : (∑ k ∈ Finset.range n, f k) =
      (∑ k ∈ Finset.range (m + 1), f k) + ∑ k ∈ Finset.range m, f (m + 1 + k) := by
    have hn : n = (m + 1) + m := by dsimp [n]; omega
    rw [hn]
    exact Finset.sum_range_add f (m + 1) m
  have hfirst : (∑ k ∈ Finset.range (m + 1), f k) = f 0 + ∑ r ∈ Finset.range m, f (r + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have hf0 : f 0 = 1 := by
    dsimp [f]
    norm_num
  rw [hfirst, htail, hf0] at hsplit
  have hgoal : (∑ k ∈ Finset.range n, f k) =
      1 + 2 * ∑ r ∈ Finset.range m, f (r + 1) := by
    rw [hsplit]
    ring
  rw [← hgoal]
  exact hsum0

/-! ## Finite cyclic binary-quadratic-form models -/

/-- A finite cyclic class-group model: an order `n ≥ 2`, a negative
discriminant `Δ`, and a finite set of reduced primitive integral binary
quadratic forms of discriminant `Δ`, of cardinality `n`.  The common pole
residue `R` is kept as an explicit parameter of the cancellation theorems. -/
structure CyclicFormModel where
  order : ℕ
  order_ge_two : 2 ≤ order
  discr : ℤ
  discr_neg : discr < 0
  forms : Finset RamanujanPetersson.Hurwitz.BQF
  forms_disc : ∀ f ∈ forms, f.disc = discr
  forms_reduced : ∀ f ∈ forms, f.IsReduced
  forms_primitive : ∀ f ∈ forms, f.IsPrimitive
  forms_card : forms.card = order

/-- Every character of the cyclic class group of a model sums to zero when it
is nontrivial; the common residue `R` is therefore killed. -/
theorem model_character_orthogonality (M : CyclicFormModel) [NeZero M.order]
    (χ : Multiplicative (ZMod M.order) →* ℂˣ) (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod M.order), (χ g : ℂ)) * R = 0 :=
  character_orthogonality M.order M.order_ge_two χ hχ R

/-- The standard additive character of a model of odd order `n = 2m+1`
cancels the common residue `R` through the real cosine combination
`1 + 2∑_{r=1}^m cos(2πjr/n)`. -/
theorem model_odd_cosine_pole_cancellation (M : CyclicFormModel) (n m : ℕ)
    (_horder : M.order = n) (hn : n = 2 * m + 1) (j : ℕ) (hj : j % n ≠ 0) (R : ℝ) :
    (1 + 2 * (∑ r ∈ Finset.range m,
      Real.cos (2 * Real.pi * (j : ℝ) * ((r + 1 : ℕ) : ℝ) /
        (n : ℝ)))) * R = 0 := by
  rw [hn] at hj ⊢
  rw [odd_cosine_combination m j hj]
  ring

/-- Direct character-sum form for a model at a concrete nontrivial `j`. -/
theorem model_cyclic_character_sum_zero (M : CyclicFormModel) [NeZero M.order]
    (j : ZMod M.order) (hj : j ≠ 0) :
    (∑ k : ZMod M.order, cyclicCharacter M.order (k * j)) = 0 :=
  cyclic_character_sum_zero M.order j hj

/-- Helper for concrete models: all forms of a list are reduced primitive
forms of the stated discriminant. -/
lemma form_checks (D : ℤ) (L : List BQF)
    (hd : ∀ f ∈ L, f.disc = D)
    (hr : ∀ f ∈ L, f.IsReduced)
    (hp : ∀ f ∈ L, f.IsPrimitive) :
    (∀ f ∈ (L.toFinset : Finset BQF), f.disc = D) ∧
    (∀ f ∈ (L.toFinset : Finset BQF), f.IsReduced) ∧
    (∀ f ∈ (L.toFinset : Finset BQF), f.IsPrimitive) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    exact hd f (List.mem_toFinset.mp hf)
  · intro f hf
    exact hr f (List.mem_toFinset.mp hf)
  · intro f hf
    exact hp f (List.mem_toFinset.mp hf)

/-! ## Five concrete models: D = 5, 23, 31, 47, 71 -/

/-- `D = 5`: discriminant `-20`, class number `2`. -/
def modelD5 : CyclicFormModel where
  order := 2
  order_ge_two := by norm_num
  discr := -20
  discr_neg := by norm_num
  forms := ({⟨1, 0, 5⟩, ⟨2, 2, 3⟩} : Finset BQF)
  forms_disc := by decide
  forms_reduced := by decide
  forms_primitive := by decide
  forms_card := by decide

/-- `D = 23`: discriminant `-23`, class number `3`. -/
def modelD23 : CyclicFormModel where
  order := 3
  order_ge_two := by norm_num
  discr := -23
  discr_neg := by norm_num
  forms := ({⟨1, 1, 6⟩, ⟨2, 1, 3⟩, ⟨2, -1, 3⟩} : Finset BQF)
  forms_disc := by decide
  forms_reduced := by decide
  forms_primitive := by decide
  forms_card := by decide

/-- `D = 31`: discriminant `-31`, class number `3`. -/
def modelD31 : CyclicFormModel where
  order := 3
  order_ge_two := by norm_num
  discr := -31
  discr_neg := by norm_num
  forms := ({⟨1, 1, 8⟩, ⟨2, 1, 4⟩, ⟨2, -1, 4⟩} : Finset BQF)
  forms_disc := by decide
  forms_reduced := by decide
  forms_primitive := by decide
  forms_card := by decide

/-- `D = 47`: discriminant `-47`, class number `5`. -/
def modelD47 : CyclicFormModel where
  order := 5
  order_ge_two := by norm_num
  discr := -47
  discr_neg := by norm_num
  forms := ({⟨1, 1, 12⟩, ⟨2, 1, 6⟩, ⟨2, -1, 6⟩, ⟨3, 1, 4⟩, ⟨3, -1, 4⟩} : Finset BQF)
  forms_disc := by decide
  forms_reduced := by decide
  forms_primitive := by decide
  forms_card := by decide

/-- `D = 71`: discriminant `-71`, class number `7`. -/
def modelD71 : CyclicFormModel where
  order := 7
  order_ge_two := by norm_num
  discr := -71
  discr_neg := by norm_num
  forms := ({⟨1, 1, 18⟩, ⟨2, 1, 9⟩, ⟨2, -1, 9⟩, ⟨3, 1, 6⟩, ⟨3, -1, 6⟩,
    ⟨4, 3, 5⟩, ⟨4, -3, 5⟩} : Finset BQF)
  forms_disc := by decide
  forms_reduced := by decide
  forms_primitive := by decide
  forms_card := by decide

lemma modelD5_order : modelD5.order = 2 := rfl
lemma modelD23_order : modelD23.order = 3 := rfl
lemma modelD31_order : modelD31.order = 3 := rfl
lemma modelD47_order : modelD47.order = 5 := rfl
lemma modelD71_order : modelD71.order = 7 := rfl

/-! ## Corollaries: all five class-number forests recover the residue cancellation -/

/-- `D = 5` (`C_2`): every nontrivial character sum kills the common residue. -/
theorem D5_character_pole_cancellation (χ : Multiplicative (ZMod 2) →* ℂˣ)
    (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod 2), (χ g : ℂ)) * R = 0 := by
  have : NeZero modelD5.order := ⟨by decide⟩
  exact model_character_orthogonality modelD5 χ hχ R

/-- `D = 23` (`C_3`): every nontrivial character sum kills the common residue. -/
theorem D23_character_pole_cancellation (χ : Multiplicative (ZMod 3) →* ℂˣ)
    (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod 3), (χ g : ℂ)) * R = 0 := by
  have : NeZero modelD23.order := ⟨by decide⟩
  exact model_character_orthogonality modelD23 χ hχ R

/-- `D = 31` (`C_3`): every nontrivial character sum kills the common residue. -/
theorem D31_character_pole_cancellation (χ : Multiplicative (ZMod 3) →* ℂˣ)
    (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod 3), (χ g : ℂ)) * R = 0 := by
  have : NeZero modelD31.order := ⟨by decide⟩
  exact model_character_orthogonality modelD31 χ hχ R

/-- `D = 47` (`C_5`): every nontrivial character sum kills the common residue. -/
theorem D47_character_pole_cancellation (χ : Multiplicative (ZMod 5) →* ℂˣ)
    (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod 5), (χ g : ℂ)) * R = 0 := by
  have : NeZero modelD47.order := ⟨by decide⟩
  exact model_character_orthogonality modelD47 χ hχ R

/-- `D = 71` (`C_7`): every nontrivial character sum kills the common residue. -/
theorem D71_character_pole_cancellation (χ : Multiplicative (ZMod 7) →* ℂˣ)
    (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : Multiplicative (ZMod 7), (χ g : ℂ)) * R = 0 := by
  have : NeZero modelD71.order := ⟨by decide⟩
  exact model_character_orthogonality modelD71 χ hχ R

lemma cos_sum_range_one_div_three :
    (∑ r ∈ Finset.range 1,
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) =
      Real.cos (2 * Real.pi / 3) := by
  simp

lemma cos_sum_range_two_div_five :
    (∑ r ∈ Finset.range 2,
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))) =
      Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) := by
  simp [Finset.sum_range_succ]
  ring_nf

lemma cos_sum_range_three_div_seven :
    (∑ r ∈ Finset.range 3,
      Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ))) =
      Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) +
        Real.cos (6 * Real.pi / 7) := by
  simp [Finset.sum_range_succ]
  ring_nf

/-- `D = 5` (`n = 2`): the real `j = 1` expression `1 + cos(π) = 0` also
kills the common residue. -/
theorem D5_cosine_pole_cancellation (R : ℝ) :
    (1 + Real.cos (2 * Real.pi / 2)) * R = 0 := by
  have hcos : Real.cos (2 * Real.pi / 2) = -1 := by
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
  rw [hcos]
  ring

/-- `D = 23` (`n = 3`, `m = 1`): `(1 + 2 cos(2π/3)) * R = 0`. -/
theorem D23_cosine_pole_cancellation (R : ℝ) :
    (1 + 2 * Real.cos (2 * Real.pi / 3)) * R = 0 := by
  have h := model_odd_cosine_pole_cancellation modelD23 3 1 rfl rfl 1 (by norm_num) R
  rwa [cos_sum_range_one_div_three] at h

/-- `D = 31` (`n = 3`, `m = 1`): `(1 + 2 cos(2π/3)) * R = 0`. -/
theorem D31_cosine_pole_cancellation (R : ℝ) :
    (1 + 2 * Real.cos (2 * Real.pi / 3)) * R = 0 := by
  have h := model_odd_cosine_pole_cancellation modelD31 3 1 rfl rfl 1 (by norm_num) R
  rwa [cos_sum_range_one_div_three] at h

/-- `D = 47` (`n = 5`, `m = 2`): `(1 + 2(cos(2π/5)+cos(4π/5))) * R = 0`. -/
theorem D47_cosine_pole_cancellation (R : ℝ) :
    (1 + 2 * (Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5))) * R = 0 := by
  have h := model_odd_cosine_pole_cancellation modelD47 5 2 rfl rfl 1 (by norm_num) R
  rwa [cos_sum_range_two_div_five] at h

/-- `D = 71` (`n = 7`, `m = 3`): `(1 + 2(cos(2π/7)+cos(4π/7)+cos(6π/7))) * R = 0`. -/
theorem D71_cosine_pole_cancellation (R : ℝ) :
    (1 + 2 * (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) +
      Real.cos (6 * Real.pi / 7))) * R = 0 := by
  have h := model_odd_cosine_pole_cancellation modelD71 7 3 rfl rfl 1 (by norm_num) R
  rwa [cos_sum_range_three_div_seven] at h

/-- All five models carry negative discriminant, order `≥ 2`, and a reduced
primitive form set of the stated cardinality. -/
theorem five_models_summary :
    modelD5.discr = -20 ∧ modelD23.discr = -23 ∧ modelD31.discr = -31 ∧
    modelD47.discr = -47 ∧ modelD71.discr = -71 ∧
    modelD5.forms.card = 2 ∧ modelD23.forms.card = 3 ∧ modelD31.forms.card = 3 ∧
    modelD47.forms.card = 5 ∧ modelD71.forms.card = 7 := by
  decide

end GenericPoleCancellation
