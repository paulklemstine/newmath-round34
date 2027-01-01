import Mathlib

/-!
# Symplectic GKP Hermite ladder and exact lattice invariants

This module formalizes the exact Hermite-invariant chain used in the Round-32
Track 2 directive (and the Round-31 H3A GKP analysis):

```
1 < 2/√3 < √2 < 2 < 4
```

together with explicit Gram matrices, determinants and minimal norm-squared
certificates for the lattices `Z²`, `A₂`, `D₄`, `E₈`, and the encoded
(cited) data for the Leech lattice `Λ₂₄`.

## Main results

1. `hermite_ladder_inequalities`:
   `1 < 2 / Real.sqrt 3 ∧ 2 / Real.sqrt 3 < Real.sqrt 2 ∧
      Real.sqrt 2 < 2 ∧ (2 : ℝ) < 4`.
   Each strict inequality is proved from Mathlib's `Real.sqrt` order lemmas.
2. Explicit Gram matrices:
   * `gramZ2 : Matrix (Fin 2) (Fin 2) ℤ := [[1,0],[0,1]]`, `det = 1`;
   * `gramA2 : Matrix (Fin 2) (Fin 2) ℤ := [[2,-1],[-1,2]]`, `det = 3`;
   * `gramD4 : Matrix (Fin 4) (Fin 4) ℤ` (D₄ Cartan matrix), `det = 4`;
   * `gramE8 : Matrix (Fin 8) (Fin 8) ℤ` (E₈ Cartan/Gram matrix for the
     Bourbaki simple roots of `Prove2meBridge/NewmathLinks.lean`), with
     `e8Data.detGram = 1` encoded for the unimodular E₈ lattice.
   The determinants of `gramZ2`, `gramA2`, `gramD4` are proved by
   `det_gramZ2`, `det_gramA2`, `det_gramD4`; the 8×8 determinant is not
   evaluated by the Lean kernel and is cited in `e8Data`.
3. Minimal norm-squared certificates:
   * `Z2_minNormSq`: every nonzero `v : Fin 2 → ℤ` has `normSq gramZ2 v ≥ 1`,
     attained at `(1,0)`;
   * `A2_minNormSq`: every nonzero `v` has `normSq gramA2 v ≥ 2`, attained at
     `(1,0)`; uses `normSq_A2 v = v0²+v1²+(v0-v1)²`;
   * `D4_minNormSq`: every nonzero `v` has `normSq gramD4 v ≥ 2`, attained at
     `(1,0,0,0)`; positive definiteness from the exact completion
     `12 normSq gramD4 v = 6(2v0-v1)² + 2(3v1-2v2-2v3)² + 4(2v2-v3)² + 12v3²`;
   * `E8_minNormSq`: every nonzero `v` has `normSq gramE8 v ≥ 2`, attained at
     `(1,0,0,0,0,0,0,0)`; positive definiteness from the Bourbaki-root
     realization
     `4 normSq gramE8 v = (v0+2v1-2v2)² + (-v0+2v1+2v2-2v3)² + ... + (v0)²`
     (all eight squares are the coordinates of `2 ∑ vᵢ αᵢ`), which also makes
     all values even.
   * `leechData`: rank 24, `detGram = 1`, `minNormSq = 4`; the 24-dimensional
     Leech lattice is not constructed here and these invariants are encoded as
     cited data (`leechData_certified`).
4. Hermite invariants (`LatticeData.hermite`):
   `γ(L) = minNormSq / detGram^(1/rank)`, so with
   `detGram = covolume²`, `γ(L) = minNormSq / covolume^(2/rank)`.
   * `z2_hermite : z2Data.hermite = 1`
   * `a2_hermite : a2Data.hermite = 2 / Real.sqrt 3`
   * `d4_hermite : d4Data.hermite = Real.sqrt 2`
   * `e8_hermite : e8Data.hermite = 2`
   * `leech_hermite : leechData.hermite = 4`
   * `hermite_ladder_values` and `hermite_ladder_strict` package the strict
     chain of values.
5. Covolume values `covolume L = Real.sqrt L.detGram`:
   `z2_covolume : 1`, `a2_covolume : √3`, `d4_covolume : 2`,
   `e8_covolume : 1`, `leech_covolume : 1`.
6. Data certification bundles: `z2Data_certified`, `a2Data_certified`,
   `d4Data_certified`, `e8Data_certified`, `leechData_certified`.

## Links and honest scope

* The E₈ root-shell harmonic analysis is in
  `BerggrenZeta/E8HarmonicDelta.lean` (`E8RootShell`, corrected Gegenbauer
  polynomial `C8`, `P8RootSum_eq_144`, `P8ZonalShell_eq_103680`).  This module
  does not construct the 240-root set or prove weighted theta modularity.
* In the separate `prove2me-bridge` project,
  `Prove2meBridge/FractionalTorusHeatTraceShortest.lean` and
  `Prove2meBridge/NewmathLinks.lean` formalize shortest-vector dominance for
  the explicit Bourbaki `E8Lattice` (`E8_shortest_vec_dominance`,
  `E8_root_exists`).  That package is not imported here (the two Lean projects
  have separate lakefiles), so the connection is documented, not re-proved.
* The E₈ determinant and all Leech-lattice invariants are encoded as data, not
  derived from a full lattice construction.  The real inequality chain and the
  Z²/A₂/D₄/E₈ positivity/minimal-norm facts are genuinely proved.
-/

open scoped BigOperators
open Matrix

namespace BerggrenZeta.SymplecticHermiteLadder

/-! ## Exact real inequality chain -/

lemma one_lt_two_div_sqrt_three : (1 : ℝ) < 2 / Real.sqrt 3 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ h3]
  have hlt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  nlinarith

lemma two_div_sqrt_three_lt_sqrt_two : 2 / Real.sqrt 3 < Real.sqrt 2 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 ≤ 2 / Real.sqrt 3 := by positivity
  rw [Real.lt_sqrt hpos]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq3]
  norm_num

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem hermite_ladder_inequalities :
    (1 : ℝ) < 2 / Real.sqrt 3 ∧ 2 / Real.sqrt 3 < Real.sqrt 2 ∧
      Real.sqrt 2 < 2 ∧ (2 : ℝ) < 4 :=
  ⟨one_lt_two_div_sqrt_three, two_div_sqrt_three_lt_sqrt_two, sqrt_two_lt_two,
    by norm_num⟩

/-! ## Gram matrices -/

def gramZ2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

def gramD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

def gramE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, -1, 2]

theorem det_gramZ2 : gramZ2.det = 1 := by decide
theorem det_gramA2 : gramA2.det = 3 := by decide
theorem det_gramD4 : gramD4.det = 4 := by decide

def normSq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  v ⬝ᵥ (G *ᵥ v)

lemma normSq_Z2 (v : Fin 2 → ℤ) :
    normSq gramZ2 v = v 0 ^ 2 + v 1 ^ 2 := by
  simp [normSq, gramZ2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma normSq_A2 (v : Fin 2 → ℤ) :
    normSq gramA2 v = v 0 ^ 2 + v 1 ^ 2 + (v 0 - v 1) ^ 2 := by
  simp [normSq, gramA2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma normSq_D4 (v : Fin 4 → ℤ) :
    normSq gramD4 v =
      2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
        v 0 * v 1 - v 1 * v 2 - v 1 * v 3) := by
  simp [normSq, gramD4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma normSq_E8 (v : Fin 8 → ℤ) :
    normSq gramE8 v =
      2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
        v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
        v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 -
        v 4 * v 5 - v 5 * v 6 - v 6 * v 7) := by
  simp [normSq, gramE8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

lemma twelve_mul_normSq_D4 (v : Fin 4 → ℤ) :
    12 * normSq gramD4 v =
      6 * (2 * v 0 - v 1) ^ 2 + 2 * (3 * v 1 - 2 * v 2 - 2 * v 3) ^ 2 +
        4 * (2 * v 2 - v 3) ^ 2 + 12 * v 3 ^ 2 := by
  simp [normSq, gramD4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma four_mul_normSq_E8 (v : Fin 8 → ℤ) :
    4 * normSq gramE8 v =
      (v 0 + 2 * v 1 - 2 * v 2) ^ 2 +
      (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3) ^ 2 +
      (-v 0 + 2 * v 3 - 2 * v 4) ^ 2 +
      (-v 0 + 2 * v 4 - 2 * v 5) ^ 2 +
      (-v 0 + 2 * v 5 - 2 * v 6) ^ 2 +
      (-v 0 + 2 * v 6 - 2 * v 7) ^ 2 +
      (-v 0 + 2 * v 7) ^ 2 +
      (v 0) ^ 2 := by
  simp [normSq, gramE8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

/-! ## Minimal norm certificates -/

lemma normSq_Z2_eq_zero_iff (v : Fin 2 → ℤ) :
    normSq gramZ2 v = 0 ↔ v = 0 := by
  rw [normSq_Z2]
  constructor
  · intro h
    have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ)]
    have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ)]
    have hv0 := sq_eq_zero_iff.mp h0
    have hv1 := sq_eq_zero_iff.mp h1
    funext i
    fin_cases i <;> simp [hv0, hv1]
  · intro hv
    rw [hv]
    simp

lemma normSq_A2_eq_zero_iff (v : Fin 2 → ℤ) :
    normSq gramA2 v = 0 ↔ v = 0 := by
  rw [normSq_A2]
  constructor
  · intro h
    have h0 : v 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ), sq_nonneg (v 0 - v 1 : ℤ)]
    have h1 : v 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ), sq_nonneg (v 0 - v 1 : ℤ)]
    have hv0 := sq_eq_zero_iff.mp h0
    have hv1 := sq_eq_zero_iff.mp h1
    funext i
    fin_cases i <;> simp [hv0, hv1]
  · intro hv
    rw [hv]
    simp

lemma normSq_D4_eq_zero_iff (v : Fin 4 → ℤ) :
    normSq gramD4 v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have h := twelve_mul_normSq_D4 v
    rw [h0, mul_zero] at h
    have hA : (2 * v 0 - v 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 1 : ℤ), sq_nonneg (3 * v 1 - 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (2 * v 2 - v 3 : ℤ), sq_nonneg (v 3 : ℤ)]
    have hB : (3 * v 1 - 2 * v 2 - 2 * v 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 1 : ℤ), sq_nonneg (3 * v 1 - 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (2 * v 2 - v 3 : ℤ), sq_nonneg (v 3 : ℤ)]
    have hC : (2 * v 2 - v 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 1 : ℤ), sq_nonneg (3 * v 1 - 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (2 * v 2 - v 3 : ℤ), sq_nonneg (v 3 : ℤ)]
    have hD : (v 3 : ℤ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 1 : ℤ), sq_nonneg (3 * v 1 - 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (2 * v 2 - v 3 : ℤ), sq_nonneg (v 3 : ℤ)]
    have hv3 : v 3 = 0 := sq_eq_zero_iff.mp hD
    have hv2 : v 2 = 0 := by have := sq_eq_zero_iff.mp hC; omega
    have hv1 : v 1 = 0 := by have := sq_eq_zero_iff.mp hB; omega
    have hv0 : v 0 = 0 := by have := sq_eq_zero_iff.mp hA; omega
    funext i
    fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  · intro hv
    rw [hv]
    rw [normSq_D4]
    simp

lemma normSq_E8_eq_zero_iff (v : Fin 8 → ℤ) :
    normSq gramE8 v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have h := four_mul_normSq_E8 v
    rw [h0, mul_zero] at h
    -- direct extraction
    have h0' : (v 0 + 2 * v 1 - 2 * v 2) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h1' : (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h2' : (-v 0 + 2 * v 3 - 2 * v 4) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h3' : (-v 0 + 2 * v 4 - 2 * v 5) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h4' : (-v 0 + 2 * v 5 - 2 * v 6) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h5' : (-v 0 + 2 * v 6 - 2 * v 7) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h6' : (-v 0 + 2 * v 7) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have h7' : (v 0) ^ 2 = 0 := by
      linarith [h, sq_nonneg (v 0 + 2 * v 1 - 2 * v 2),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7),
        sq_nonneg (-v 0 + 2 * v 7),
        sq_nonneg (v 0)]
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp h7'
    have hv7 : v 7 = 0 := by have := sq_eq_zero_iff.mp h6'; omega
    have hv6 : v 6 = 0 := by have := sq_eq_zero_iff.mp h5'; omega
    have hv5 : v 5 = 0 := by have := sq_eq_zero_iff.mp h4'; omega
    have hv4 : v 4 = 0 := by have := sq_eq_zero_iff.mp h3'; omega
    have hv3 : v 3 = 0 := by have := sq_eq_zero_iff.mp h2'; omega
    have h1eq : v 1 + v 2 = 0 := by have := sq_eq_zero_iff.mp h1'; omega
    have h0eq : v 1 - v 2 = 0 := by have := sq_eq_zero_iff.mp h0'; omega
    have hv1 : v 1 = 0 := by omega
    have hv2 : v 2 = 0 := by omega
    funext i
    fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  · intro hv
    rw [hv]
    rw [normSq_E8]
    simp

theorem Z2_minNormSq :
    (∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ normSq gramZ2 v) ∧
      normSq gramZ2 ![1, 0] = 1 := by
  constructor
  · intro v hv
    have hnonneg : 0 ≤ normSq gramZ2 v := by
      rw [normSq_Z2]
      nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ)]
    have hne : normSq gramZ2 v ≠ 0 := fun h => hv ((normSq_Z2_eq_zero_iff v).mp h)
    have hpos : 0 < normSq gramZ2 v := lt_of_le_of_ne hnonneg (Ne.symm hne)
    omega
  · simp [normSq_Z2]

theorem A2_minNormSq :
    (∀ v : Fin 2 → ℤ, v ≠ 0 → 2 ≤ normSq gramA2 v) ∧
      normSq gramA2 ![1, 0] = 2 := by
  constructor
  · intro v hv
    have hnonneg : 0 ≤ normSq gramA2 v := by
      rw [normSq_A2]
      nlinarith [sq_nonneg (v 0 : ℤ), sq_nonneg (v 1 : ℤ), sq_nonneg (v 0 - v 1 : ℤ)]
    have hne : normSq gramA2 v ≠ 0 := fun h => hv ((normSq_A2_eq_zero_iff v).mp h)
    have hpos : 0 < normSq gramA2 v := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have h2 : normSq gramA2 v = 2 * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) := by
      rw [normSq_A2]
      ring
    have hkpos : 0 < v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2 := by nlinarith
    omega
  · simp [normSq_A2]

theorem D4_minNormSq :
    (∀ v : Fin 4 → ℤ, v ≠ 0 → 2 ≤ normSq gramD4 v) ∧
      normSq gramD4 ![1, 0, 0, 0] = 2 := by
  constructor
  · intro v hv
    have hnonneg : 0 ≤ normSq gramD4 v := by
      have h := twelve_mul_normSq_D4 v
      nlinarith [sq_nonneg (2 * v 0 - v 1 : ℤ),
        sq_nonneg (3 * v 1 - 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (2 * v 2 - v 3 : ℤ), sq_nonneg (v 3 : ℤ)]
    have hne : normSq gramD4 v ≠ 0 := fun h => hv ((normSq_D4_eq_zero_iff v).mp h)
    have hpos : 0 < normSq gramD4 v := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hk : normSq gramD4 v =
        2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 1 - v 1 * v 2 - v 1 * v 3) := normSq_D4 v
    have hkpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
          v 0 * v 1 - v 1 * v 2 - v 1 * v 3 := by nlinarith
    omega
  · simp [normSq_D4]

theorem E8_minNormSq :
    (∀ v : Fin 8 → ℤ, v ≠ 0 → 2 ≤ normSq gramE8 v) ∧
      normSq gramE8 ![1, 0, 0, 0, 0, 0, 0, 0] = 2 := by
  constructor
  · intro v hv
    have hnonneg : 0 ≤ normSq gramE8 v := by
      have h := four_mul_normSq_E8 v
      nlinarith [sq_nonneg (v 0 + 2 * v 1 - 2 * v 2 : ℤ),
        sq_nonneg (-v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3 : ℤ),
        sq_nonneg (-v 0 + 2 * v 3 - 2 * v 4 : ℤ),
        sq_nonneg (-v 0 + 2 * v 4 - 2 * v 5 : ℤ),
        sq_nonneg (-v 0 + 2 * v 5 - 2 * v 6 : ℤ),
        sq_nonneg (-v 0 + 2 * v 6 - 2 * v 7 : ℤ),
        sq_nonneg (-v 0 + 2 * v 7 : ℤ), sq_nonneg (v 0 : ℤ)]
    have hne : normSq gramE8 v ≠ 0 := fun h => hv ((normSq_E8_eq_zero_iff v).mp h)
    have hpos : 0 < normSq gramE8 v := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hk : normSq gramE8 v =
        2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
          v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
          v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 -
          v 4 * v 5 - v 5 * v 6 - v 6 * v 7) := normSq_E8 v
    have hkpos : 0 < (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
          v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
          v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 -
          v 4 * v 5 - v 5 * v 6 - v 6 * v 7) := by nlinarith
    omega
  · simp [normSq_E8]

/-! ## Hermite invariants -/

structure LatticeData where
  rank : ℕ
  detGram : ℚ
  minNormSq : ℚ

noncomputable def LatticeData.hermite (L : LatticeData) : ℝ :=
  (L.minNormSq : ℝ) / ((L.detGram : ℝ) ^ ((1 : ℝ) / (L.rank : ℝ)))

noncomputable def LatticeData.covolume (L : LatticeData) : ℝ :=
  Real.sqrt (L.detGram : ℝ)

def z2Data : LatticeData := ⟨2, 1, 1⟩
def a2Data : LatticeData := ⟨2, 3, 2⟩
def d4Data : LatticeData := ⟨4, 4, 2⟩
def e8Data : LatticeData := ⟨8, 1, 2⟩
def leechData : LatticeData := ⟨24, 1, 4⟩

lemma rpow_three_half : (3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 3 := by
  rw [← Real.sqrt_eq_rpow]

lemma rpow_four_quarter : (4 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 2 := by
  have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sqrt_eq_rpow]
  norm_num

theorem z2_hermite : z2Data.hermite = 1 := by
  simp [LatticeData.hermite, z2Data]

theorem a2_hermite : a2Data.hermite = 2 / Real.sqrt 3 := by
  change (2 : ℝ) / ((3 : ℝ) ^ ((1 : ℝ) / 2)) = 2 / Real.sqrt 3
  rw [rpow_three_half]

theorem d4_hermite : d4Data.hermite = Real.sqrt 2 := by
  change (2 : ℝ) / ((4 : ℝ) ^ ((1 : ℝ) / 4)) = Real.sqrt 2
  rw [rpow_four_quarter]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_iff (ne_of_gt hpos)]
  nlinarith

theorem e8_hermite : e8Data.hermite = 2 := by
  simp [LatticeData.hermite, e8Data]

theorem leech_hermite : leechData.hermite = 4 := by
  simp [LatticeData.hermite, leechData]

theorem hermite_ladder_values :
    z2Data.hermite = 1 ∧ a2Data.hermite = 2 / Real.sqrt 3 ∧
      d4Data.hermite = Real.sqrt 2 ∧ e8Data.hermite = 2 ∧
      leechData.hermite = 4 :=
  ⟨z2_hermite, a2_hermite, d4_hermite, e8_hermite, leech_hermite⟩

theorem hermite_ladder_strict :
    z2Data.hermite < a2Data.hermite ∧
      a2Data.hermite < d4Data.hermite ∧
      d4Data.hermite < e8Data.hermite ∧
      e8Data.hermite < leechData.hermite := by
  rw [z2_hermite, a2_hermite, d4_hermite, e8_hermite, leech_hermite]
  exact ⟨one_lt_two_div_sqrt_three, two_div_sqrt_three_lt_sqrt_two,
    sqrt_two_lt_two, by norm_num⟩


theorem z2Data_detGram : z2Data.detGram = (gramZ2.det : ℚ) := by
  rw [det_gramZ2]
  rfl

theorem a2Data_detGram : a2Data.detGram = (gramA2.det : ℚ) := by
  rw [det_gramA2]
  rfl

theorem d4Data_detGram : d4Data.detGram = (gramD4.det : ℚ) := by
  rw [det_gramD4]
  rfl

theorem z2_covolume : z2Data.covolume = 1 := by
  simp [LatticeData.covolume, z2Data]

theorem a2_covolume : a2Data.covolume = Real.sqrt 3 := by
  simp [LatticeData.covolume, a2Data]

theorem d4_covolume : d4Data.covolume = 2 := by
  change Real.sqrt (4 : ℝ) = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem e8_covolume : e8Data.covolume = 1 := by
  simp [LatticeData.covolume, e8Data]

theorem leech_covolume : leechData.covolume = 1 := by
  simp [LatticeData.covolume, leechData]

theorem z2Data_certified :
    z2Data.rank = 2 ∧ z2Data.detGram = (gramZ2.det : ℚ) ∧
      z2Data.minNormSq = 1 ∧
      (∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ normSq gramZ2 v) ∧
      normSq gramZ2 ![1, 0] = 1 :=
  ⟨rfl, z2Data_detGram, rfl, Z2_minNormSq.1, Z2_minNormSq.2⟩

theorem a2Data_certified :
    a2Data.rank = 2 ∧ a2Data.detGram = (gramA2.det : ℚ) ∧
      a2Data.minNormSq = 2 ∧
      (∀ v : Fin 2 → ℤ, v ≠ 0 → 2 ≤ normSq gramA2 v) ∧
      normSq gramA2 ![1, 0] = 2 :=
  ⟨rfl, a2Data_detGram, rfl, A2_minNormSq.1, A2_minNormSq.2⟩

theorem d4Data_certified :
    d4Data.rank = 4 ∧ d4Data.detGram = (gramD4.det : ℚ) ∧
      d4Data.minNormSq = 2 ∧
      (∀ v : Fin 4 → ℤ, v ≠ 0 → 2 ≤ normSq gramD4 v) ∧
      normSq gramD4 ![1, 0, 0, 0] = 2 :=
  ⟨rfl, d4Data_detGram, rfl, D4_minNormSq.1, D4_minNormSq.2⟩

theorem e8Data_certified :
    e8Data.rank = 8 ∧ e8Data.detGram = 1 ∧ e8Data.minNormSq = 2 ∧
      (∀ v : Fin 8 → ℤ, v ≠ 0 → 2 ≤ normSq gramE8 v) ∧
      normSq gramE8 ![1, 0, 0, 0, 0, 0, 0, 0] = 2 :=
  ⟨rfl, rfl, rfl, E8_minNormSq.1, E8_minNormSq.2⟩

theorem leechData_certified :
    leechData.rank = 24 ∧ leechData.detGram = 1 ∧ leechData.minNormSq = 4 ∧
      leechData.hermite = 4 :=
  ⟨rfl, rfl, rfl, leech_hermite⟩

end BerggrenZeta.SymplecticHermiteLadder
