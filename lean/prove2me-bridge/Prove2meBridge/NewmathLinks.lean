import Prove2meBridge.RationalLargeSieve
import Prove2meBridge.FractionalTorusHeatTrace
import Prove2meBridge.FractionalTorusHeatTraceShortest
import Prove2meBridge.BinaryQuadraticForm
import Prove2meBridge.BinaryQuadraticFormCard_automorphs
import Prove2meBridge.BinaryQuadraticFormExistsUnique_reduced_and_finite
import Prove2meBridge.FiniteAbelianPoleCancellation
import Prove2meBridge.NonAbelianTraceCancellation
import Prove2meBridge.SiegelGramInvariance
import Prove2meBridge.AffineCoboundaryInvariance

/-!
# Newmath bridge corollaries

Specializations of the copied Prove2me theorems to the objects used in the
newmath project (D = -20 and D = -23 class groups, the 2-dimensional Gaussian
lattice Epstein zeta function, and the Möbius primitivity detector).
-/

namespace NewmathBridge

open scoped BigOperators
open scoped Matrix

/-- The exact conclusion of the Prove2me Gauss–Dedekind theorem, packaged so that
it can be instantiated at a concrete discriminant. -/
def GaussDedekindConclusion (a b : ℤ)
    (I : ℤ → ℤ → Ideal (QuadraticAlgebra ℤ a b)) : Prop :=
  (∀ A B C : ℤ, B ^ 2 - 4 * A * C = b ^ 2 + 4 * a → 0 < A → Int.gcd A (Int.gcd B C) = 1 →
      ∃ J : Ideal (QuadraticAlgebra ℤ a b), ∃ ν : QuadraticAlgebra ℤ a b,
        ν ≠ 0 ∧ I A B * J = Ideal.span {ν}) ∧
    (∀ A B C A' B' C' : ℤ,
      B ^ 2 - 4 * A * C = b ^ 2 + 4 * a → 0 < A → Int.gcd A (Int.gcd B C) = 1 →
      B' ^ 2 - 4 * A' * C' = b ^ 2 + 4 * a → 0 < A' → Int.gcd A' (Int.gcd B' C') = 1 →
      ((∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ x y : ℤ,
          A' * x ^ 2 + B' * x * y + C' * y ^ 2 =
            A * (γ 0 0 * x + γ 0 1 * y) ^ 2 +
              B * (γ 0 0 * x + γ 0 1 * y) * (γ 1 0 * x + γ 1 1 * y) +
              C * (γ 1 0 * x + γ 1 1 * y) ^ 2) ↔
        ∃ α β : QuadraticAlgebra ℤ a b, α ≠ 0 ∧ β ≠ 0 ∧
          Ideal.span {α} * I A B = Ideal.span {β} * I A' B')) ∧
    (∀ J : Ideal (QuadraticAlgebra ℤ a b),
      (∃ K : Ideal (QuadraticAlgebra ℤ a b), ∃ ν : QuadraticAlgebra ℤ a b,
        ν ≠ 0 ∧ J * K = Ideal.span {ν}) →
      ∃ A B C : ℤ, B ^ 2 - 4 * A * C = b ^ 2 + 4 * a ∧ 0 < A ∧ Int.gcd A (Int.gcd B C) = 1 ∧
        ∃ α β : QuadraticAlgebra ℤ a b, α ≠ 0 ∧ β ≠ 0 ∧
          Ideal.span {α} * J = Ideal.span {β} * I A B)

/-- The ideal map `I A B = (A, (-(b+B)/2))` for the order of discriminant `-20`
(`a = -5`, `b = 0`). -/
def idealMapD20 (A B : ℤ) : Ideal (QuadraticAlgebra ℤ (-5) 0) :=
  Ideal.span {(A : QuadraticAlgebra ℤ (-5) 0), ⟨-((0 + B) / 2), 1⟩}

/-- The ideal map `I A B = (A, (-(b+B)/2))` for the order of discriminant `-23`
(`a = -6`, `b = 1`). -/
def idealMapD23 (A B : ℤ) : Ideal (QuadraticAlgebra ℤ (-6) 1) :=
  Ideal.span {(A : QuadraticAlgebra ℤ (-6) 1), ⟨-((1 + B) / 2), 1⟩}

/-- Gauss–Dedekind correspondence specialized to discriminant `-20` (newmath
class-number forest `h(-20) = 2`). -/
theorem gaussDedekind_D_neg20 :
    GaussDedekindConclusion (-5) 0 idealMapD20 :=
  BinaryQuadraticForm.formClasses_equiv_idealClasses
    (-5) 0 (by norm_num) idealMapD20 (fun _ _ => rfl)

/-- Gauss–Dedekind correspondence specialized to discriminant `-23` (newmath
weight-1 forest `h(-23) = 3`). -/
theorem gaussDedekind_D_neg23 :
    GaussDedekindConclusion (-6) 1 idealMapD23 :=
  BinaryQuadraticForm.formClasses_equiv_idealClasses
    (-6) 1 (by norm_num) idealMapD23 (fun _ _ => rfl)

/-- The reduced forms of discriminant `-20`. -/
theorem reducedForms_D_neg20 :
    RamanujanPetersson.Hurwitz.reducedForms (-20) =
      ({⟨1, 0, 5⟩, ⟨2, 2, 3⟩} : Finset RamanujanPetersson.Hurwitz.BQF) := by
  decide

/-- The reduced forms of discriminant `-23`. -/
theorem reducedForms_D_neg23 :
    RamanujanPetersson.Hurwitz.reducedForms (-23) =
      ({⟨1, 1, 6⟩, ⟨2, 1, 3⟩, ⟨2, -1, 3⟩} : Finset RamanujanPetersson.Hurwitz.BQF) := by
  decide

/-- Möbius detector of coprimality evaluated on `gcd(2, 3) = 1`. -/
theorem mobius_coprime_detector_2_3 :
    ∑ d ∈ (Nat.gcd 2 3).divisors, (ArithmeticFunction.moebius d : ℂ) = 1 := by
  simpa using RationalLargeSieve.coprime_detector 2 3

/-- Möbius detector of coprimality evaluated on `gcd(2, 4) = 2`. -/
theorem mobius_coprime_detector_2_4 :
    ∑ d ∈ (Nat.gcd 2 4).divisors, (ArithmeticFunction.moebius d : ℂ) = 0 := by
  have h := RationalLargeSieve.coprime_detector 2 4
  norm_num at h ⊢
  exact h

/-- The standard square lattice `ℤ² ⊂ ℝ²` (newmath Gaussian lattice `ℤ[i]`). -/
abbrev stdLattice2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

/-- The Prove2me Epstein-zeta theorem at `d = 2`, argument `2s`, i.e. for the
quadratic-form series `∑_{n ∈ ℤ² \ {0}} ‖n‖^{-2s} = ∑ (m²+n²)^{-s}` with
`s > 1`. -/
theorem epsteinZeta_stdLattice2_two_mul {s : ℝ} (hs : 1 < s) :
    Summable (fun n : { n : stdLattice2 // (n : EuclideanSpace ℝ (Fin 2)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin 2))‖ ^ (-(2 * s))) ∧
    0 < FractionalTorusHeatTrace.epsteinZeta stdLattice2 (2 * s) ∧
    (∀ s' : ℝ, s ≤ s' →
      FractionalTorusHeatTrace.epsteinZeta stdLattice2 (2 * s') ≤
        FractionalTorusHeatTrace.shortestNonzeroLength stdLattice2 ^ (2 * s - 2 * s') *
          FractionalTorusHeatTrace.epsteinZeta stdLattice2 (2 * s)) := by
  have h := FractionalTorusHeatTrace.epsteinZeta_summable_and_bound
    2 (by norm_num) stdLattice2 (2 * s) (by push_cast; linarith [hs])
  refine ⟨h.1, h.2.1, ?_⟩
  intro s' hs'
  exact h.2.2 (2 * s') (by linarith [hs, hs'])

/-! ## E8 norm-counting and shortest-vector dominance -/

/-- The eight Bourbaki simple roots of `E_8` as coordinate vectors in
`Fin 8 → ℝ` (all have norm squared `2`; the Gram matrix is integral and the
matrix of roots has determinant `-1`, so they form a basis of `E_8`). -/
noncomputable def e8Vec : Fin 8 → (Fin 8 → ℝ)
  | 0 => ![1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2]
  | 1 => ![1, 1, 0, 0, 0, 0, 0, 0]
  | 2 => ![-1, 1, 0, 0, 0, 0, 0, 0]
  | 3 => ![0, -1, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, -1, 1, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, -1, 1, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, -1, 1, 0, 0]
  | 7 => ![0, 0, 0, 0, 0, -1, 1, 0]

/-- Linear independence of the eight simple root coordinate vectors: solving
the eight coordinate equations forces all coefficients to vanish. -/
lemma e8Vec_linind : LinearIndependent ℝ e8Vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have coord : ∀ k : Fin 8, (∑ i : Fin 8, g i * e8Vec i k) = 0 := by
    intro k
    have h := congrFun hg k
    simpa [Finset.sum_apply] using h
  have h0 := coord 0
  have h1 := coord 1
  have h2 := coord 2
  have h3 := coord 3
  have h4 := coord 4
  have h5 := coord 5
  have h6 := coord 6
  have h7 := coord 7
  simp [Fin.sum_univ_eight, e8Vec] at h0 h1 h2 h3 h4 h5 h6 h7
  have hg0 : g 0 = 0 := by linarith
  have hg7 : g 7 = 0 := by linarith
  have hg6 : g 6 = 0 := by linarith
  have hg5 : g 5 = 0 := by linarith
  have hg4 : g 4 = 0 := by linarith
  have hg3 : g 3 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2
  · exact hg3
  · exact hg4
  · exact hg5
  · exact hg6
  · exact hg7

/-- The simple roots as vectors of `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def e8VecE (i : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (e8Vec i)

lemma e8VecE_linind : LinearIndependent ℝ e8VecE := by
  let f : (Fin 8 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.toLinearMap
  have hf_inj : f.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.injective
  have h := e8Vec_linind.map' f hf_inj
  have hfun : (fun i => f (e8Vec i)) = e8VecE := by
    funext i
    rfl
  change LinearIndependent ℝ (fun i => f (e8Vec i)) at h
  rwa [hfun] at h

/-- A real basis of `ℝ^8` consisting of the eight `E_8` simple roots. -/
noncomputable def e8Basis : Module.Basis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)) :=
  basisOfLinearIndependentOfCardEqFinrank e8VecE_linind (by simp)

/-- The `E_8` root lattice `span_ℤ` of the eight simple roots. -/
noncomputable def E8Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 8)) :=
  Submodule.span ℤ (Set.range e8Basis)

instance : DiscreteTopology E8Lattice := by
  change DiscreteTopology (Submodule.span ℤ (Set.range e8Basis))
  infer_instance

instance : IsZLattice ℝ E8Lattice := by
  change IsZLattice ℝ (Submodule.span ℤ (Set.range e8Basis))
  infer_instance

lemma e8Basis_coe (i : Fin 8) : (e8Basis i : EuclideanSpace ℝ (Fin 8)) = e8VecE i := by
  rw [e8Basis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank e8VecE_linind _) i

lemma e8_root_mem : (e8Basis 0 : EuclideanSpace ℝ (Fin 8)) ∈ E8Lattice :=
  Submodule.subset_span ⟨0, rfl⟩

lemma e8_root_norm_sq : ‖(e8Basis 0 : EuclideanSpace ℝ (Fin 8))‖ ^ 2 = 2 := by
  rw [e8Basis_coe]
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin 8, ‖(e8Vec 0) i‖ ^ 2) = 2
  simp [Fin.sum_univ_eight, e8Vec]
  norm_num

lemma e8_root_norm : ‖(e8Basis 0 : EuclideanSpace ℝ (Fin 8))‖ = Real.sqrt 2 := by
  calc
    ‖(e8Basis 0 : EuclideanSpace ℝ (Fin 8))‖
        = Real.sqrt (‖(e8Basis 0 : EuclideanSpace ℝ (Fin 8))‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [e8_root_norm_sq]

lemma e8_root_ne_zero : (e8Basis 0 : EuclideanSpace ℝ (Fin 8)) ≠ 0 := by
  intro h
  have h2 := e8_root_norm_sq
  rw [h] at h2
  simp at h2

/-- **E8 shortest-vector dominance.**  The shortest nonzero length of the
`E_8` lattice is positive, is at most `√2` (because a root has norm `√2`), and
is a lower bound for the norm of every nonzero vector of `E_8`. -/
theorem E8_shortest_vec_dominance :
    0 < FractionalTorusHeatTrace.shortestNonzeroLength E8Lattice ∧
    FractionalTorusHeatTrace.shortestNonzeroLength E8Lattice ≤ Real.sqrt 2 ∧
    (∀ v : E8Lattice, (v : EuclideanSpace ℝ (Fin 8)) ≠ 0 →
      FractionalTorusHeatTrace.shortestNonzeroLength E8Lattice ≤
        ‖(v : EuclideanSpace ℝ (Fin 8))‖) := by
  have h := FractionalTorusHeatTrace.shortestNonzeroLength_pos_and_le 8 (by norm_num) E8Lattice
  refine ⟨h.1, ?_, ?_⟩
  · have hle := h.2 (e8Basis 0) e8_root_mem e8_root_ne_zero
    rwa [e8_root_norm] at hle
  · intro v hv
    exact h.2 v v.2 hv

/-- Number of nonzero lattice vectors of exact Euclidean norm `r` in `E_8`. -/
noncomputable def normShellCount (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) (r : ℝ) : ℕ :=
  Nat.card {v : L // ‖(v : EuclideanSpace ℝ (Fin 8))‖ = r}

/-- Shortest-vector dominance for norm shells: there are no lattice vectors of
norm `r` when `0 < r < shortestNonzeroLength L`. -/
theorem normShellCount_eq_zero_of_lt_shortest (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8)))
    [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} (hrpos : 0 < r)
    (hr : r < FractionalTorusHeatTrace.shortestNonzeroLength L) :
    normShellCount L r = 0 := by
  have hshort := FractionalTorusHeatTrace.shortestNonzeroLength_pos_and_le 8 (by norm_num) L
  have hempty : IsEmpty {v : L // ‖(v : EuclideanSpace ℝ (Fin 8))‖ = r} := by
    refine ⟨?_⟩
    rintro ⟨v, hv⟩
    by_cases hv0 : (v : EuclideanSpace ℝ (Fin 8)) = 0
    · have hr0 : r = 0 := by
        rw [← hv]
        simp [hv0]
      linarith
    · have hle := hshort.2 (v : EuclideanSpace ℝ (Fin 8)) v.2 hv0
      rw [hv] at hle
      linarith
  unfold normShellCount
  rw [Nat.card_eq_zero]
  exact Or.inl hempty

/-- The `E_8` lattice has a nonzero root of norm `√2` (`e8Basis 0`), so the
`√2` norm shell is nonempty. -/
theorem E8_root_exists :
    ∃ v : E8Lattice, (v : EuclideanSpace ℝ (Fin 8)) ≠ 0 ∧
      ‖(v : EuclideanSpace ℝ (Fin 8))‖ = Real.sqrt 2 :=
  ⟨⟨e8Basis 0, e8_root_mem⟩, e8_root_ne_zero, e8_root_norm⟩

/-- Epstein-zeta summability, positivity and shortest-length tail bound for the
`E_8` lattice in dimension `8`, at every `s > 8`. -/
theorem E8_epsteinZeta {s : ℝ} (hs : 8 < s) :
    Summable (fun n : { n : E8Lattice // (n : EuclideanSpace ℝ (Fin 8)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin 8))‖ ^ (-s)) ∧
    0 < FractionalTorusHeatTrace.epsteinZeta E8Lattice s ∧
    (∀ s' : ℝ, s ≤ s' →
      FractionalTorusHeatTrace.epsteinZeta E8Lattice s' ≤
        FractionalTorusHeatTrace.shortestNonzeroLength E8Lattice ^ (s - s') *
          FractionalTorusHeatTrace.epsteinZeta E8Lattice s) :=
  FractionalTorusHeatTrace.epsteinZeta_summable_and_bound 8 (by norm_num) E8Lattice s
    (by push_cast; linarith)

/-! ## Möbius primitive detector for Berggren/Gaussian norm counting -/

/-- The Möbius-weight sum over Gaussian norm representations `x^2 + y^2 = N`
inside the box `[-N,N]^2`. -/
noncomputable def gaussianPrimitiveMobiusSum (N : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N),
    if p.1 ^ 2 + p.2 ^ 2 = (N : ℤ) then
      ∑ d ∈ (Nat.gcd p.1.natAbs p.2.natAbs).divisors,
        (ArithmeticFunction.moebius d : ℂ)
    else 0

/-- Count of primitive Gaussian norm representations `x^2 + y^2 = N` in the
box `[-N,N]^2`.  These are the coprime Euclidean parameter pairs `(m,n)`
feeding the Berggren tree, whose hypotenuse is `c = m^2 + n^2`. -/
noncomputable def gaussianPrimitiveCount (N : ℕ) : ℕ :=
  (((Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 = (N : ℤ) ∧
      Nat.Coprime p.1.natAbs p.2.natAbs)).card

/-- The Möbius primitive detector of `RationalLargeSieve.coprime_detector`
summed over Gaussian norm representations equals the primitive Berggren
parameter count. -/
theorem gaussianPrimitiveCount_eq_mobiusSum (N : ℕ) :
    gaussianPrimitiveMobiusSum N = (gaussianPrimitiveCount N : ℂ) := by
  classical
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)
  let P : ℤ × ℤ → Prop := fun p => p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)
  unfold gaussianPrimitiveMobiusSum gaussianPrimitiveCount
  change (∑ p ∈ S, if P p then
      ∑ d ∈ (Nat.gcd p.1.natAbs p.2.natAbs).divisors,
        (ArithmeticFunction.moebius d : ℂ)
    else 0) = ((S.filter (fun p => P p ∧
      Nat.Coprime p.1.natAbs p.2.natAbs)).card : ℂ)
  rw [← Finset.sum_filter]
  have hterm : ∀ p ∈ S.filter P,
      (∑ d ∈ (Nat.gcd p.1.natAbs p.2.natAbs).divisors,
        (ArithmeticFunction.moebius d : ℂ)) =
      if Nat.Coprime p.1.natAbs p.2.natAbs then (1 : ℂ) else 0 := by
    intro p _
    exact RationalLargeSieve.coprime_detector p.1.natAbs p.2.natAbs
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  have hfilter : (S.filter P).filter (fun p => Nat.Coprime p.1.natAbs p.2.natAbs) =
      S.filter (fun p => P p ∧ Nat.Coprime p.1.natAbs p.2.natAbs) := by
    ext p
    simp [and_assoc]
  rw [hfilter]
  simp

/-! ## Finite abelian pole cancellation (Round 31 Track 2) -/

/-- General finite abelian character orthogonality applied to any common pole
residue `R`. -/
theorem finite_abelian_character_pole_cancellation {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) (R : ℂ) :
    (∑ g : G, (χ g : ℂ)) * R = 0 :=
  FiniteAbelianPoleCancellation.character_pole_cancellation χ hχ R

/-- The first nontrivial character of the biquadratic genus group
`C_2 × C_2` kills the common residue. -/
theorem biquadratic_chi1_pole_cancellation (R : ℂ) :
    (∑ g : Multiplicative (ZMod 2 × ZMod 2),
      (FiniteAbelianPoleCancellation.chiC2C2_1 g : ℂ)) * R = 0 :=
  FiniteAbelianPoleCancellation.biquadratic_chi1_pole_cancellation R

/-- Basic data of the two biquadratic genus models: discriminants `-84` and
`-120`, each with four reduced primitive forms. -/
theorem biquadratic_models_summary :
    FiniteAbelianPoleCancellation.modelD84.discr = -84 ∧
    FiniteAbelianPoleCancellation.modelD120.discr = -120 ∧
    FiniteAbelianPoleCancellation.modelD84.forms.card = 4 ∧
    FiniteAbelianPoleCancellation.modelD120.forms.card = 4 :=
  FiniteAbelianPoleCancellation.biquadratic_models_summary

/-! ## Non-abelian trace cancellation (Round 32 Track 2) -/

/-- For any finite group `G` (no commutativity) and any complex matrix
representation with no nonzero invariant vector, the group average vanishes. -/
theorem nonabelian_group_average_eq_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : NonAbelianTraceCancellation.HasNoInvariantVector ρ) :
    (∑ g : G, ρ g) = 0 :=
  NonAbelianTraceCancellation.group_average_eq_zero ρ hρ

/-- For any finite group `G` and invariant-vector-free representation, the sum
of traces vanishes. -/
theorem nonabelian_trace_sum_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : NonAbelianTraceCancellation.HasNoInvariantVector ρ) :
    (∑ g : G, Matrix.trace (ρ g)) = 0 :=
  NonAbelianTraceCancellation.trace_sum_eq_zero ρ hρ

/-- For any finite group `G`, invariant-vector-free representation, and common
residue `R : ℂ`, the trace sum times `R` vanishes. -/
theorem nonabelian_trace_mul_residue_zero {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : NonAbelianTraceCancellation.HasNoInvariantVector ρ) (R : ℂ) :
    (∑ g : G, Matrix.trace (ρ g)) * R = 0 :=
  NonAbelianTraceCancellation.trace_mul_residue_zero ρ hρ R

/-- The standard two-dimensional irreducible representation of `S₃` has no
nonzero invariant vector. -/
theorem s3_invariant_free :
    NonAbelianTraceCancellation.HasNoInvariantVector NonAbelianTraceCancellation.rhoS3 :=
  NonAbelianTraceCancellation.rhoS3_invariant_free

/-- The group average of the standard two-dimensional `S₃` representation is
zero. -/
theorem s3_group_average_eq_zero :
    (∑ g : Equiv.Perm (Fin 3), NonAbelianTraceCancellation.rhoS3 g) = 0 :=
  NonAbelianTraceCancellation.s3_group_average_eq_zero

/-- The trace sum of the standard two-dimensional `S₃` representation is zero. -/
theorem s3_trace_sum_zero :
    (∑ g : Equiv.Perm (Fin 3), Matrix.trace (NonAbelianTraceCancellation.rhoS3 g)) = 0 :=
  NonAbelianTraceCancellation.s3_trace_sum_zero

/-- The trace sum of the standard two-dimensional `S₃` representation times any
common residue `R` is zero. -/
theorem s3_trace_mul_residue_zero (R : ℂ) :
    (∑ g : Equiv.Perm (Fin 3), Matrix.trace (NonAbelianTraceCancellation.rhoS3 g)) * R = 0 :=
  NonAbelianTraceCancellation.s3_trace_mul_residue_zero R

/-! ## Siegel Gram invariance (Round 33 Track 2) -/

/-- Cauchy–Schwarz for the standard real inner product on `ℝ^d`. -/
theorem siegel_cauchy_schwarz_sq {d : ℕ} (v w : Fin d → ℝ) :
    (SiegelGramInvariance.dotR v w) ^ 2 ≤
      SiegelGramInvariance.normSqR v * SiegelGramInvariance.normSqR w :=
  SiegelGramInvariance.cauchy_schwarz_sq v w

/-- The `2 × 2` Gram matrix of a pair of real vectors is positive semidefinite. -/
theorem siegel_gram_posSemidef {d : ℕ} (v1 v2 : Fin d → ℝ) :
    (SiegelGramInvariance.gramMatrix v1 v2).PosSemidef :=
  SiegelGramInvariance.gramMatrix_posSemidef v1 v2

/-- The determinant of the `2 × 2` Gram matrix is nonnegative. -/
theorem siegel_gram_det_nonneg {d : ℕ} (v1 v2 : Fin d → ℝ) :
    0 ≤ (SiegelGramInvariance.gramMatrix v1 v2).det :=
  SiegelGramInvariance.det_gramMatrix_nonneg v1 v2

/-- `det (Uᵀ T U) = det T * (det U)²` for real `T` and integer `U`. -/
theorem siegel_gram_det_conj (T : Matrix (Fin 2) (Fin 2) ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (Matrix.transpose (SiegelGramInvariance.liftInt2 U) * T * SiegelGramInvariance.liftInt2 U).det =
      T.det * ((U.det : ℝ) ^ 2) :=
  SiegelGramInvariance.det_conj_transpose_mul T U

/-- Unimodular invariance `det (Uᵀ T U) = det T` for `det U = ±1`. -/
theorem siegel_gram_det_unimodular (T : Matrix (Fin 2) (Fin 2) ℝ)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1 ∨ U.det = -1) :
    (Matrix.transpose (SiegelGramInvariance.liftInt2 U) * T * SiegelGramInvariance.liftInt2 U).det =
      T.det :=
  SiegelGramInvariance.det_conj_transpose_mul_eq_of_det_pm_one T U hU

/-- Even-lattice integer Gram matrices have even diagonal entries. -/
theorem siegel_evenLattice_gramInt_diag_even {d : ℕ} {L : Submodule ℤ (Fin d → ℤ)}
    (hL : SiegelGramInvariance.IsEvenLattice L) {v1 v2 : Fin d → ℤ}
    (h1 : v1 ∈ L) (h2 : v2 ∈ L) :
    Even (SiegelGramInvariance.gramInt v1 v2 0 0) ∧
      Even (SiegelGramInvariance.gramInt v1 v2 1 1) :=
  SiegelGramInvariance.evenLattice_gramInt_diag_even hL h1 h2

/-- An integral quadratic form even on all of `ℤ^n` has even Gram diagonal. -/
theorem siegel_even_qform_gram_diag_even {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : ∀ v : Fin n → ℤ, Even (SiegelGramInvariance.qformInt G v)) (i : Fin n) :
    Even (G i i) :=
  SiegelGramInvariance.even_qform_gram_diag_even G hG i

/-- Even-lattice real Gram diagonals are even integers. -/
theorem siegel_evenLattice_realGram_diagonal_even {d : ℕ}
    {L : Submodule ℤ (Fin d → ℤ)} (hL : SiegelGramInvariance.IsEvenLattice L)
    {v1 v2 : Fin d → ℤ} (h1 : v1 ∈ L) (h2 : v2 ∈ L) :
    (∃ m : ℤ, SiegelGramInvariance.gramMatrix
        (SiegelGramInvariance.toRealVec v1) (SiegelGramInvariance.toRealVec v2) 0 0 =
          (2 * (m : ℝ))) ∧
    (∃ m : ℤ, SiegelGramInvariance.gramMatrix
        (SiegelGramInvariance.toRealVec v1) (SiegelGramInvariance.toRealVec v2) 1 1 =
          (2 * (m : ℝ))) :=
  SiegelGramInvariance.evenLattice_realGram_diagonal_even hL h1 h2


/-! ## Affine semidirect product and coboundary invariance (Round 34 Track 1) -/

/-- Associativity of the affine semidirect product law
`(M₁,t₁) * (M₂,t₂) = (M₁M₂, t₁ + M₁t₂)`. -/
theorem affine_mul_assoc {R : Type*} [CommRing R]
    (g h k : AffineCoboundaryInvariance.Aff R) :
    AffineCoboundaryInvariance.mul (AffineCoboundaryInvariance.mul g h) k =
      AffineCoboundaryInvariance.mul g (AffineCoboundaryInvariance.mul h k) :=
  AffineCoboundaryInvariance.mul_assoc g h k

theorem affine_one_mul {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) :
    AffineCoboundaryInvariance.mul AffineCoboundaryInvariance.one g = g :=
  AffineCoboundaryInvariance.one_mul g

theorem affine_mul_one {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) :
    AffineCoboundaryInvariance.mul g AffineCoboundaryInvariance.one = g :=
  AffineCoboundaryInvariance.mul_one g

/-- Two-sided inverse on the determinant-one locus. -/
theorem affine_mul_inv {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) (hg : g.1.det = 1) :
    AffineCoboundaryInvariance.mul g (AffineCoboundaryInvariance.inv g) =
      AffineCoboundaryInvariance.one :=
  AffineCoboundaryInvariance.mul_inv g hg

theorem affine_inv_mul {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) (hg : g.1.det = 1) :
    AffineCoboundaryInvariance.mul (AffineCoboundaryInvariance.inv g) g =
      AffineCoboundaryInvariance.one :=
  AffineCoboundaryInvariance.inv_mul g hg

/-- Left conjugation by `(I,v₀)` shifts the translation by `(I - M) v₀`. -/
theorem affine_conj_left_translation {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) (v0 : Fin 2 → R) :
    AffineCoboundaryInvariance.mul
        (AffineCoboundaryInvariance.mul (AffineCoboundaryInvariance.translation v0) g)
        (AffineCoboundaryInvariance.inv (AffineCoboundaryInvariance.translation v0)) =
      (g.1, g.2 + ((1 : Matrix (Fin 2) (Fin 2) R) - g.1) *ᵥ v0) :=
  AffineCoboundaryInvariance.conj_left_translation g v0

/-- Right conjugation by `(I,v₀)` shifts the translation by `(M - I) v₀`. -/
theorem affine_conj_right_translation {R : Type*} [CommRing R]
    (g : AffineCoboundaryInvariance.Aff R) (v0 : Fin 2 → R) :
    AffineCoboundaryInvariance.mul
        (AffineCoboundaryInvariance.mul (AffineCoboundaryInvariance.inv
          (AffineCoboundaryInvariance.translation v0)) g)
        (AffineCoboundaryInvariance.translation v0) =
      (g.1, g.2 + ((g.1 - (1 : Matrix (Fin 2) (Fin 2) R)) *ᵥ v0)) :=
  AffineCoboundaryInvariance.conj_right_translation g v0

/-- Coboundary translations multiply: `(M,(M-I)v₀)*(N,(N-I)v₀) = (MN,(MN-I)v₀)`. -/
theorem affine_coboundary_mul {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    AffineCoboundaryInvariance.mul ((M, AffineCoboundaryInvariance.coboundary M v0) :
        AffineCoboundaryInvariance.Aff R)
        ((N, AffineCoboundaryInvariance.coboundary N v0) :
          AffineCoboundaryInvariance.Aff R) =
      (M * N, AffineCoboundaryInvariance.coboundary (M * N) v0) :=
  AffineCoboundaryInvariance.coboundary_mul M N v0

/-- The coboundary affine element `(M,(M-I)v₀)` fixes `-v₀`. -/
theorem affine_coboundary_fixed_point {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    M *ᵥ (-v0) + AffineCoboundaryInvariance.coboundary M v0 = -v0 :=
  AffineCoboundaryInvariance.coboundary_fixed_point M v0

/-- The coboundary element is right-conjugate by `(I,v₀)` to the linear element. -/
theorem affine_coboundary_eq_conj_right {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) :
    ((M, AffineCoboundaryInvariance.coboundary M v0) :
        AffineCoboundaryInvariance.Aff R) =
      AffineCoboundaryInvariance.mul
        (AffineCoboundaryInvariance.mul
          (AffineCoboundaryInvariance.inv (AffineCoboundaryInvariance.translation v0))
          (M, 0))
        (AffineCoboundaryInvariance.translation v0) :=
  AffineCoboundaryInvariance.coboundary_eq_conj_right M v0

/-- Mod-`p` specialization of the right-conjugation formula. -/
theorem affine_conj_right_mod_p (p : ℕ)
    (g : AffineCoboundaryInvariance.Aff (ZMod p)) (v0 : Fin 2 → ZMod p) :
    AffineCoboundaryInvariance.mul
        (AffineCoboundaryInvariance.mul
          (AffineCoboundaryInvariance.inv (AffineCoboundaryInvariance.translation v0)) g)
        (AffineCoboundaryInvariance.translation v0) =
      (g.1, g.2 + AffineCoboundaryInvariance.coboundary g.1 v0) :=
  AffineCoboundaryInvariance.conj_right_mod_p p g v0

end NewmathBridge
