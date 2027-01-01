import Mathlib

namespace BerggrenZeta

abbrev GaussPt := ℤ × ℤ

def gaussNorm (p : GaussPt) : ℕ := p.1.natAbs ^ 2 + p.2.natAbs ^ 2

def IsPrimitive (p : GaussPt) : Prop := Nat.Coprime p.1.natAbs p.2.natAbs

def normBox (N : ℕ) : Finset GaussPt :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

@[simp] lemma mem_normBox {N : ℕ} {p : GaussPt} :
    p ∈ normBox N ↔ p.1.natAbs ≤ N ∧ p.2.natAbs ≤ N := by
  simp only [normBox, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

noncomputable def primSet (N : ℕ) : Finset GaussPt := by
  classical
  exact (normBox N).filter (fun p => gaussNorm p = N ∧ IsPrimitive p)

@[simp] lemma mem_primSet {N : ℕ} {p : GaussPt} :
    p ∈ primSet N ↔ gaussNorm p = N ∧ IsPrimitive p := by
  classical
  simp only [primSet, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨hN, hprim⟩
    refine ⟨?_, hN, hprim⟩
    rw [mem_normBox]
    have hle : gaussNorm p ≤ N := le_of_eq hN
    have h1 : p.1.natAbs ^ 2 ≤ N := by
      simp only [gaussNorm] at hle; omega
    have h2 : p.2.natAbs ^ 2 ≤ N := by
      simp only [gaussNorm] at hle; omega
    constructor
    · by_contra h
      have hgt : N < p.1.natAbs := by omega
      have hsq : N ^ 2 < p.1.natAbs ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      nlinarith
    · by_contra h
      have hgt : N < p.2.natAbs := by omega
      have hsq : N ^ 2 < p.2.natAbs ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      nlinarith

def axisSet : Finset GaussPt :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

def diagSet : Finset GaussPt :=
  {(1, 1), (1, -1), (-1, 1), (-1, -1)}

lemma mem_axisSet_iff (p : GaussPt) :
    p ∈ axisSet ↔ (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = -1 ∧ p.2 = 0) ∨
      (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = -1) := by
  rcases p with ⟨m, n⟩
  simp only [axisSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

lemma mem_diagSet_iff (p : GaussPt) :
    p ∈ diagSet ↔ (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = -1) ∨
      (p.1 = -1 ∧ p.2 = 1) ∨ (p.1 = -1 ∧ p.2 = -1) := by
  rcases p with ⟨m, n⟩
  simp only [diagSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

lemma axisSet_card : axisSet.card = 4 := by decide

lemma diagSet_card : diagSet.card = 4 := by decide

/-- Opposite-parity interior condition (primitive is carried by membership in `primSet`). -/
def InteriorOpp (p : GaussPt) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Odd (p.1 + p.2)

/-- Odd-odd interior condition (diagonals excluded by unequal absolute values). -/
def OddOddInterior (p : GaussPt) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1.natAbs ≠ p.2.natAbs ∧ Odd p.1 ∧ Odd p.2

noncomputable def axisPart (N : ℕ) : Finset GaussPt := by
  classical
  exact (primSet N).filter (fun p => p ∈ axisSet)

noncomputable def diagPart (N : ℕ) : Finset GaussPt := by
  classical
  exact (primSet N).filter (fun p => p ∈ diagSet)

noncomputable def interiorOppPart (N : ℕ) : Finset GaussPt := by
  classical
  exact (primSet N).filter InteriorOpp

noncomputable def oddOddInteriorPart (N : ℕ) : Finset GaussPt := by
  classical
  exact (primSet N).filter OddOddInterior

noncomputable def treeSet (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun t => 0 < t.2 ∧ t.2 < t.1 ∧ Nat.Coprime t.1 t.2 ∧ Odd (t.1 + t.2) ∧
      t.1 ^ 2 + t.2 ^ 2 = N)

@[simp] lemma mem_treeSet {N : ℕ} {t : ℕ × ℕ} :
    t ∈ treeSet N ↔ 0 < t.2 ∧ t.2 < t.1 ∧ Nat.Coprime t.1 t.2 ∧
      Odd (t.1 + t.2) ∧ t.1 ^ 2 + t.2 ^ 2 = N := by
  classical
  simp only [treeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · rintro ⟨h2, h21, hcop, hodd, hnorm⟩
    refine ⟨⟨?_, ?_⟩, h2, h21, hcop, hodd, hnorm⟩
    · have hle : t.1 ^ 2 ≤ N := by omega
      have h1 : t.1 ≤ t.1 ^ 2 := by nlinarith [Nat.zero_le t.1]
      omega
    · have hle : t.2 ^ 2 ≤ N := by omega
      have h2' : t.2 ≤ t.2 ^ 2 := by nlinarith [Nat.zero_le t.2]
      omega

/-- Sorted absolute coordinates: `(max |m|, min |m|)`. -/
def sortedAbs (p : GaussPt) : ℕ × ℕ :=
  if p.1.natAbs < p.2.natAbs then (p.2.natAbs, p.1.natAbs)
  else (p.1.natAbs, p.2.natAbs)

def orbitPt (t : ℕ × ℕ) : Fin 8 → GaussPt
  | 0 => ((t.1 : ℤ), (t.2 : ℤ))
  | 1 => ((t.1 : ℤ), -(t.2 : ℤ))
  | 2 => (-(t.1 : ℤ), (t.2 : ℤ))
  | 3 => (-(t.1 : ℤ), -(t.2 : ℤ))
  | 4 => ((t.2 : ℤ), (t.1 : ℤ))
  | 5 => ((t.2 : ℤ), -(t.1 : ℤ))
  | 6 => (-(t.2 : ℤ), (t.1 : ℤ))
  | 7 => (-(t.2 : ℤ), -(t.1 : ℤ))

def orbit (t : ℕ × ℕ) : Finset GaussPt :=
  Finset.univ.image (orbitPt t)

lemma orbit_card (t : ℕ × ℕ) (h20 : 0 < t.2) (h21 : t.2 < t.1) :
    (orbit t).card = 8 := by
  rw [orbit, Finset.card_image_of_injective]
  · simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [orbitPt] at h <;> omega

lemma sortedAbs_orbitPt (t : ℕ × ℕ) (h20 : 0 < t.2) (h21 : t.2 < t.1) (k : Fin 8) :
    sortedAbs (orbitPt t k) = t := by
  rcases t with ⟨a, b⟩
  fin_cases k <;> simp [sortedAbs, orbitPt] <;> omega

lemma gaussNorm_orbitPt (t : ℕ × ℕ) (k : Fin 8) :
    gaussNorm (orbitPt t k) = t.1 ^ 2 + t.2 ^ 2 := by
  rcases t with ⟨a, b⟩
  fin_cases k <;> simp [gaussNorm, orbitPt] <;> ring

lemma isPrimitive_orbitPt {t : ℕ × ℕ} (hcop : Nat.Coprime t.1 t.2) (k : Fin 8) :
    IsPrimitive (orbitPt t k) := by
  rcases t with ⟨a, b⟩
  fin_cases k <;> simp [IsPrimitive, orbitPt] <;>
    first | exact hcop | exact Nat.coprime_comm.mpr hcop

lemma odd_sum_orbitPt {t : ℕ × ℕ} (hodd : Odd (t.1 + t.2)) (k : Fin 8) :
    Odd ((orbitPt t k).1 + (orbitPt t k).2) := by
  rcases t with ⟨a, b⟩
  have hadd : Odd ((a : ℤ) + (b : ℤ)) := by
    have := hodd.natCast (R := ℤ)
    simpa [Nat.cast_add] using this
  have hsub : Odd ((a : ℤ) - (b : ℤ)) := by
    have heq : (a : ℤ) - (b : ℤ) = ((a : ℤ) + (b : ℤ)) - 2 * (b : ℤ) := by ring
    rw [heq]
    exact hadd.sub_even (even_two_mul (b : ℤ))
  have hnadd : Odd (-((a : ℤ) + (b : ℤ))) := hadd.neg
  have hnsub : Odd (-((a : ℤ) - (b : ℤ))) := hsub.neg
  fin_cases k <;> simp [orbitPt] <;>
    first
      | exact hadd | exact hsub | exact hnadd | exact hnsub
      | (simpa [add_comm] using hadd)
      | (simpa [sub_eq_add_neg, add_comm] using hsub)
      | (simpa [sub_eq_add_neg, add_comm] using hnsub)
      | (simpa [add_comm] using hnadd)

lemma nonzero_orbitPt (t : ℕ × ℕ) (h20 : 0 < t.2) (h21 : t.2 < t.1) (k : Fin 8) :
    (orbitPt t k).1 ≠ 0 ∧ (orbitPt t k).2 ≠ 0 := by
  rcases t with ⟨a, b⟩
  fin_cases k <;> simp [orbitPt] <;> omega

lemma mem_orbit_sortedAbs (p : GaussPt) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hne : p.1.natAbs ≠ p.2.natAbs) : p ∈ orbit (sortedAbs p) := by
  rcases p with ⟨x, y⟩
  by_cases hxneg : x < 0
  · have hx : x = -(x.natAbs : ℤ) := by
      have h := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hxneg))
      rw [Int.natAbs_neg] at h
      omega
    by_cases hyneg : y < 0
    · have hy : y = -(y.natAbs : ℤ) := by
        have h := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hyneg))
        rw [Int.natAbs_neg] at h
        omega
      by_cases hlt : x.natAbs < y.natAbs
      · refine Finset.mem_image.mpr ⟨7, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_pos hlt, orbitPt]; conv_rhs => rw [hx, hy]
      · have hgt : y.natAbs < x.natAbs := by omega
        refine Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_neg hlt, orbitPt]; conv_rhs => rw [hx, hy]
    · have hypos : 0 < y := by omega
      have hy : y = (y.natAbs : ℤ) := by
        have h := Int.natAbs_of_nonneg (le_of_lt hypos)
        omega
      by_cases hlt : x.natAbs < y.natAbs
      · refine Finset.mem_image.mpr ⟨6, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_pos hlt, orbitPt]; conv_rhs => rw [hx, hy]
      · have hgt : y.natAbs < x.natAbs := by omega
        refine Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_neg hlt, orbitPt]; conv_rhs => rw [hx, hy]
  · have hxpos : 0 < x := by omega
    have hx : x = (x.natAbs : ℤ) := by
      have h := Int.natAbs_of_nonneg (le_of_lt hxpos)
      omega
    by_cases hyneg : y < 0
    · have hy : y = -(y.natAbs : ℤ) := by
        have h := Int.natAbs_of_nonneg (le_of_lt (neg_pos.mpr hyneg))
        rw [Int.natAbs_neg] at h
        omega
      by_cases hlt : x.natAbs < y.natAbs
      · refine Finset.mem_image.mpr ⟨5, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_pos hlt, orbitPt]; conv_rhs => rw [hx, hy]
      · have hgt : y.natAbs < x.natAbs := by omega
        refine Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_neg hlt, orbitPt]; conv_rhs => rw [hx, hy]
    · have hypos : 0 < y := by omega
      have hy : y = (y.natAbs : ℤ) := by
        have h := Int.natAbs_of_nonneg (le_of_lt hypos)
        omega
      by_cases hlt : x.natAbs < y.natAbs
      · refine Finset.mem_image.mpr ⟨4, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_pos hlt, orbitPt]; conv_rhs => rw [hx, hy]
      · have hgt : y.natAbs < x.natAbs := by omega
        refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
        simp only [sortedAbs, if_neg hlt, orbitPt]; conv_rhs => rw [hx, hy]

lemma mem_axisPart {N : ℕ} {p : GaussPt} :
    p ∈ axisPart N ↔ gaussNorm p = N ∧ IsPrimitive p ∧ p ∈ axisSet := by
  classical
  simp [axisPart, mem_primSet, and_assoc]

lemma mem_diagPart {N : ℕ} {p : GaussPt} :
    p ∈ diagPart N ↔ gaussNorm p = N ∧ IsPrimitive p ∧ p ∈ diagSet := by
  classical
  simp [diagPart, mem_primSet, and_assoc]

lemma mem_interiorOppPart {N : ℕ} {p : GaussPt} :
    p ∈ interiorOppPart N ↔ gaussNorm p = N ∧ IsPrimitive p ∧ InteriorOpp p := by
  classical
  simp [interiorOppPart, mem_primSet, and_assoc]

lemma mem_oddOddInteriorPart {N : ℕ} {p : GaussPt} :
    p ∈ oddOddInteriorPart N ↔ gaussNorm p = N ∧ IsPrimitive p ∧ OddOddInterior p := by
  classical
  simp [oddOddInteriorPart, mem_primSet, and_assoc]

lemma odd_natAbs_add_of_odd_add (a b : ℤ) (h : Odd (a + b)) :
    Odd (a.natAbs + b.natAbs) := by
  rcases Int.even_or_odd a with ha | ha
  · have hb : Odd b := by
      rcases ha with ⟨ka, hka⟩
      rcases h with ⟨k, hk⟩
      refine ⟨k - ka, ?_⟩
      omega
    exact (Int.natAbs_even.mpr ha).add_odd (Int.natAbs_odd.mpr hb)
  · have hb : Even b := by
      rcases ha with ⟨ka, hka⟩
      rcases h with ⟨k, hk⟩
      refine ⟨k - ka, ?_⟩
      omega
    exact (Int.natAbs_even.mpr hb).odd_add (Int.natAbs_odd.mpr ha)

lemma sortedAbs_pos (p : GaussPt) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    0 < (sortedAbs p).2 := by
  rcases p with ⟨x, y⟩
  simp only [sortedAbs]
  split_ifs <;> simp <;> omega

lemma sortedAbs_lt (p : GaussPt) (hne : p.1.natAbs ≠ p.2.natAbs) :
    (sortedAbs p).2 < (sortedAbs p).1 := by
  rcases p with ⟨x, y⟩
  simp only [sortedAbs]
  split_ifs with h
  · omega
  · omega

lemma sortedAbs_norm (p : GaussPt) :
    (sortedAbs p).1 ^ 2 + (sortedAbs p).2 ^ 2 = gaussNorm p := by
  rcases p with ⟨x, y⟩
  simp only [sortedAbs, gaussNorm]
  split_ifs <;> ring

lemma sortedAbs_coprime (p : GaussPt) (h : IsPrimitive p) :
    Nat.Coprime (sortedAbs p).1 (sortedAbs p).2 := by
  rcases p with ⟨x, y⟩
  simp only [sortedAbs, IsPrimitive] at h ⊢
  split_ifs
  · exact Nat.coprime_comm.mpr h
  · exact h

lemma sortedAbs_odd_sum (p : GaussPt) (h : Odd (p.1 + p.2)) :
    Odd ((sortedAbs p).1 + (sortedAbs p).2) := by
  rcases p with ⟨x, y⟩
  have h' := odd_natAbs_add_of_odd_add x y h
  simp only [sortedAbs]
  split_ifs
  · simpa [Nat.add_comm] using h'
  · exact h'

lemma abs_ne_of_odd_add (p : GaussPt) (h : Odd (p.1 + p.2)) :
    p.1.natAbs ≠ p.2.natAbs := by
  intro heq
  have h' : p.1 = p.2 ∨ p.1 = -p.2 := Int.natAbs_eq_natAbs_iff.mp heq
  rcases h' with h1 | h2
  · rw [h1] at h
    rcases h with ⟨k, hk⟩
    omega
  · rw [h2] at h
    rw [neg_add_cancel] at h
    rcases h with ⟨k, hk⟩
    omega

lemma orbit_subset_interiorOppPart (N : ℕ) (t : ℕ × ℕ) (ht : t ∈ treeSet N) :
    orbit t ⊆ interiorOppPart N := by
  intro p hp
  rw [orbit, Finset.mem_image] at hp
  obtain ⟨k, -, rfl⟩ := hp
  rw [mem_treeSet] at ht
  rw [mem_interiorOppPart]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gaussNorm_orbitPt, ht.2.2.2.2]
  · exact isPrimitive_orbitPt ht.2.2.1 k
  · exact (nonzero_orbitPt t ht.1 ht.2.1 k).1
  · exact (nonzero_orbitPt t ht.1 ht.2.1 k).2
  · exact odd_sum_orbitPt ht.2.2.2.1 k

lemma interiorOppPart_eq_biUnion (N : ℕ) :
    interiorOppPart N = (treeSet N).biUnion orbit := by
  ext p
  constructor
  · intro hp
    rw [mem_interiorOppPart] at hp
    obtain ⟨hN, hprim, h1, h2, hodd⟩ := hp
    have hne : p.1.natAbs ≠ p.2.natAbs := abs_ne_of_odd_add p hodd
    have ht : sortedAbs p ∈ treeSet N := by
      rw [mem_treeSet]
      refine ⟨sortedAbs_pos p h1 h2, sortedAbs_lt p hne, ?_, ?_, ?_⟩
      · exact sortedAbs_coprime p hprim
      · exact sortedAbs_odd_sum p hodd
      · rw [sortedAbs_norm, hN]
    rw [Finset.mem_biUnion]
    exact ⟨sortedAbs p, ht, mem_orbit_sortedAbs p h1 h2 hne⟩
  · intro hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    exact orbit_subset_interiorOppPart N t ht hpt

lemma interiorOppPart_card (N : ℕ) :
    (interiorOppPart N).card = 8 * (treeSet N).card := by
  rw [interiorOppPart_eq_biUnion]
  rw [Finset.card_biUnion]
  · have hsum : (∑ u ∈ treeSet N, (orbit u).card) = ∑ _u ∈ treeSet N, 8 := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [mem_treeSet] at ht
      exact orbit_card t ht.1 ht.2.1
    rw [hsum]
    simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · intro t1 ht1 t2 ht2 hne
    simp only [Finset.mem_coe] at ht1 ht2
    rw [mem_treeSet] at ht1 ht2
    change Disjoint (orbit t1) (orbit t2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [orbit, Finset.mem_image] at hp1 hp2
    obtain ⟨k1, -, rfl⟩ := hp1
    obtain ⟨k2, -, hk⟩ := hp2
    -- hk : orbitPt t2 k2 = orbitPt t1 k1
    have h1 : sortedAbs (orbitPt t1 k1) = t1 := sortedAbs_orbitPt t1 ht1.1 ht1.2.1 k1
    have h2 : sortedAbs (orbitPt t1 k1) = t2 := by
      rw [← hk]
      exact sortedAbs_orbitPt t2 ht2.1 ht2.2.1 k2
    exact hne (h1.symm.trans h2)

def mulOnePlusI (q : GaussPt) : GaussPt := (q.1 - q.2, q.1 + q.2)

def divOnePlusI (p : GaussPt) : GaussPt := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)

lemma mulOnePlusI_divOnePlusI {p : GaussPt} (h1 : Odd p.1) (h2 : Odd p.2) :
    mulOnePlusI (divOnePlusI p) = p := by
  rcases p with ⟨m, n⟩
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  have h1' : (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 := by
    have h : 2 * a + 1 + (2 * b + 1) = (a + b + 1) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have h2' : (2 * b + 1 - (2 * a + 1)) / 2 = b - a := by
    have h : 2 * b + 1 - (2 * a + 1) = (b - a) * 2 := by ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  simp only [mulOnePlusI, divOnePlusI, h1', h2']
  ext <;> ring

lemma divOnePlusI_mulOnePlusI (q : GaussPt) :
    divOnePlusI (mulOnePlusI q) = q := by
  rcases q with ⟨a, b⟩
  have h1 : (a - b + (a + b)) / 2 = a := by
    have h : a - b + (a + b) = a * 2 := by ring
    rw [h, Int.mul_ediv_cancel a (by norm_num)]
  have h2 : (a + b - (a - b)) / 2 = b := by
    have h : a + b - (a - b) = b * 2 := by ring
    rw [h, Int.mul_ediv_cancel b (by norm_num)]
  simp only [divOnePlusI, mulOnePlusI]
  rw [h1, h2]

lemma gaussNorm_mulOnePlusI (q : GaussPt) :
    gaussNorm (mulOnePlusI q) = 2 * gaussNorm q := by
  rcases q with ⟨a, b⟩
  simp only [mulOnePlusI, gaussNorm]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [sq_abs, sq_abs, sq_abs, sq_abs]
  ring

lemma gaussNorm_divOnePlusI {p : GaussPt} (h1 : Odd p.1) (h2 : Odd p.2) :
    gaussNorm p = 2 * gaussNorm (divOnePlusI p) := by
  have h := gaussNorm_mulOnePlusI (divOnePlusI p)
  rw [mulOnePlusI_divOnePlusI h1 h2] at h
  exact h

lemma odd_divOnePlusI_sum {p : GaussPt} (h1 : Odd p.1) (h2 : Odd p.2) :
    Odd ((divOnePlusI p).1 + (divOnePlusI p).2) := by
  have h := mulOnePlusI_divOnePlusI h1 h2
  have hsecond := congrArg Prod.snd h
  simp only [mulOnePlusI] at hsecond
  rw [hsecond]
  exact h2

lemma mulOnePlusI_coords {p : GaussPt} (h1 : Odd p.1) (h2 : Odd p.2) :
    (divOnePlusI p).1 - (divOnePlusI p).2 = p.1 ∧
      (divOnePlusI p).1 + (divOnePlusI p).2 = p.2 := by
  have h := mulOnePlusI_divOnePlusI h1 h2
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  simp only [mulOnePlusI] at hf hs
  exact ⟨hf, hs⟩

lemma odd_mulOnePlusI_of_odd_sum {q : GaussPt} (h : Odd (q.1 + q.2)) :
    Odd (q.1 - q.2) ∧ Odd (q.1 + q.2) := by
  have hsub : q.1 - q.2 = (q.1 + q.2) - 2 * q.2 := by ring
  refine ⟨?_, h⟩
  rw [hsub]
  exact h.sub_even (even_two_mul q.2)

lemma coprime_mulOnePlusI_of_opposite {q : GaussPt}
    (hcop : Nat.Coprime q.1.natAbs q.2.natAbs) (hodd : Odd (q.1 + q.2)) :
    Nat.Coprime (q.1 - q.2).natAbs (q.1 + q.2).natAbs := by
  have hcopI : IsCoprime q.1 q.2 := Int.isCoprime_iff_nat_coprime.mpr hcop
  have hsubb : IsCoprime (q.1 - q.2) q.2 := by
    have := hcopI.add_mul_left_left (-1)
    simpa using this
  have hodd_sub : Odd (q.1 - q.2) := (odd_mulOnePlusI_of_odd_sum hodd).1
  have hcop2 : IsCoprime (q.1 - q.2) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (Int.natAbs_odd.mpr hodd_sub).coprime_two_right
  have hmul : IsCoprime (q.1 - q.2) (2 * q.2) := hcop2.mul_right hsubb
  have hadd : IsCoprime (q.1 - q.2) ((q.1 - q.2) + 2 * q.2) := by
    have := hmul.add_mul_left_right 1
    simpa [add_comm, add_left_comm, add_assoc] using this
  have heq : (q.1 - q.2) + 2 * q.2 = q.1 + q.2 := by ring
  rw [heq] at hadd
  exact Int.isCoprime_iff_nat_coprime.mp hadd

lemma coprime_divOnePlusI_of_odd {p : GaussPt}
    (hcop : Nat.Coprime p.1.natAbs p.2.natAbs) (h1 : Odd p.1) (h2 : Odd p.2) :
    Nat.Coprime (divOnePlusI p).1.natAbs (divOnePlusI p).2.natAbs := by
  have hcoords := mulOnePlusI_coords h1 h2
  have hcopI : IsCoprime p.1 p.2 := Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨x, y, hxy⟩ := hcopI
  have hbe : (divOnePlusI p).1 * (x + y) + (divOnePlusI p).2 * (y - x) = 1 := by
    have hx := hcoords.1
    have hy := hcoords.2
    calc (divOnePlusI p).1 * (x + y) + (divOnePlusI p).2 * (y - x)
        = ((divOnePlusI p).1 - (divOnePlusI p).2) * x +
            ((divOnePlusI p).1 + (divOnePlusI p).2) * y := by ring
      _ = p.1 * x + p.2 * y := by rw [hx, hy]
      _ = x * p.1 + y * p.2 := by ring
      _ = 1 := hxy
  have hbe' : (x + y) * (divOnePlusI p).1 + (y - x) * (divOnePlusI p).2 = 1 := by
    rw [mul_comm (x + y), mul_comm (y - x)]
    exact hbe
  exact Int.isCoprime_iff_nat_coprime.mp ⟨x + y, y - x, hbe'⟩

lemma divOnePlusI_mem_interiorOppPart {M : ℕ} {p : GaussPt}
    (hp : p ∈ oddOddInteriorPart (2 * M)) :
    divOnePlusI p ∈ interiorOppPart M := by
  rw [mem_oddOddInteriorPart] at hp
  obtain ⟨hnorm, hprim, h1, h2, hne, hodd1, hodd2⟩ := hp
  rw [mem_interiorOppPart]
  have hcoords := mulOnePlusI_coords hodd1 hodd2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hgd := gaussNorm_divOnePlusI hodd1 hodd2
    omega
  · exact coprime_divOnePlusI_of_odd hprim hodd1 hodd2
  · intro hq
    apply hne
    have hp1 : p.1 = -(p.2) := by
      rw [← hcoords.1, ← hcoords.2, hq]
      ring
    rw [hp1, Int.natAbs_neg]
  · intro hq
    apply hne
    have hp1p2 : p.1 = p.2 := by
      rw [← hcoords.1, ← hcoords.2, hq]
      ring
    rw [hp1p2]
  · exact odd_divOnePlusI_sum hodd1 hodd2

lemma mulOnePlusI_mem_oddOddInteriorPart {M : ℕ} {q : GaussPt}
    (hq : q ∈ interiorOppPart M) :
    mulOnePlusI q ∈ oddOddInteriorPart (2 * M) := by
  rw [mem_interiorOppPart] at hq
  obtain ⟨hnorm, hprim, h1, h2, hodd⟩ := hq
  rw [mem_oddOddInteriorPart]
  have hodd_pair := odd_mulOnePlusI_of_odd_sum hodd
  refine ⟨?_, ?_, ?_, ?_, ?_, hodd_pair.1, hodd_pair.2⟩
  · change gaussNorm (mulOnePlusI q) = 2 * M
    rw [gaussNorm_mulOnePlusI, hnorm]
  · simp only [IsPrimitive, mulOnePlusI]
    exact coprime_mulOnePlusI_of_opposite hprim hodd
  · intro hzero
    simp only [mulOnePlusI] at hzero
    rcases hodd with ⟨k, hk⟩
    omega
  · intro hzero
    simp only [mulOnePlusI] at hzero
    rcases hodd with ⟨k, hk⟩
    omega
  · intro heq
    have h' := Int.natAbs_eq_natAbs_iff.mp heq
    rcases h' with hh | hh
    · apply h2
      simp only [mulOnePlusI] at hh
      omega
    · apply h1
      simp only [mulOnePlusI] at hh
      omega

lemma oddOddInteriorPart_two_mul_card (M : ℕ) :
    (oddOddInteriorPart (2 * M)).card = (interiorOppPart M).card := by
  refine Finset.card_bij' (fun p _ => divOnePlusI p) (fun q _ => mulOnePlusI q)
    (fun p hp => divOnePlusI_mem_interiorOppPart hp)
    (fun q hq => mulOnePlusI_mem_oddOddInteriorPart hq)
    (fun p hp => ?_) (fun q hq => divOnePlusI_mulOnePlusI q)
  rw [mem_oddOddInteriorPart] at hp
  obtain ⟨_, _, _, _, _, hodd1, hodd2⟩ := hp
  exact mulOnePlusI_divOnePlusI hodd1 hodd2

lemma oddOddInteriorPart_card (N : ℕ) :
    (oddOddInteriorPart N).card =
      if 2 ∣ N then (interiorOppPart (N / 2)).card else 0 := by
  by_cases h : 2 ∣ N
  · obtain ⟨M, rfl⟩ := h
    rw [if_pos ⟨M, rfl⟩]
    have hdiv : 2 * M / 2 = M := by omega
    rw [hdiv, oddOddInteriorPart_two_mul_card M]
  · rw [if_neg h]
    rw [Finset.card_eq_zero]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    rw [mem_oddOddInteriorPart] at hp
    obtain ⟨hN, _, _, _, _, hodd1, hodd2⟩ := hp
    apply h
    have ho1 : Odd p.1.natAbs := Int.natAbs_odd.mpr hodd1
    have ho2 : Odd p.2.natAbs := Int.natAbs_odd.mpr hodd2
    have heven : Even (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) :=
      (ho1.pow (n := 2)).add_odd (ho2.pow (n := 2))
    have h2dvd : 2 ∣ gaussNorm p := even_iff_two_dvd.mp heven
    rwa [hN] at h2dvd

lemma not_even_even_of_coprime {a b : ℤ} (hcop : Nat.Coprime a.natAbs b.natAbs)
    (ha : Even a) (hb : Even b) : False := by
  have ha2 : 2 ∣ a.natAbs := even_iff_two_dvd.mp (Int.natAbs_even.mpr ha)
  have hb2 : 2 ∣ b.natAbs := even_iff_two_dvd.mp (Int.natAbs_even.mpr hb)
  have hg : 2 ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd ha2 hb2
  rw [hcop.gcd_eq_one] at hg
  have := Nat.le_of_dvd (by norm_num) hg
  omega

lemma mem_primSet_cases {N : ℕ} {p : GaussPt} (hp : p ∈ primSet N) :
    p ∈ axisSet ∨ p ∈ diagSet ∨ InteriorOpp p ∨ OddOddInterior p := by
  rw [mem_primSet] at hp
  obtain ⟨hN, hprim⟩ := hp
  rcases p with ⟨x, y⟩
  simp only [IsPrimitive] at hprim
  by_cases hx0 : x = 0
  · subst x
    have hy1 : y.natAbs = 1 := (Nat.coprime_zero_left y.natAbs).mp hprim
    have hy : y = 1 ∨ y = -1 := Int.natAbs_eq_iff.mp hy1
    rcases hy with rfl | rfl
    · left; simp [mem_axisSet_iff]
    · left; simp [mem_axisSet_iff]
  · by_cases hy0 : y = 0
    · subst y
      have hx1 : x.natAbs = 1 := (Nat.coprime_zero_right x.natAbs).mp hprim
      have hx : x = 1 ∨ x = -1 := Int.natAbs_eq_iff.mp hx1
      rcases hx with rfl | rfl
      · left; simp [mem_axisSet_iff]
      · left; simp [mem_axisSet_iff]
    · rcases Int.even_or_odd x with hxe | hxo <;>
        rcases Int.even_or_odd y with hye | hyo
      · exact absurd (not_even_even_of_coprime hprim hxe hye) (fun h => h)
      · have hodd : Odd (x + y) := hxe.add_odd hyo
        right; right; left
        exact ⟨hx0, hy0, hodd⟩
      · have hodd : Odd (x + y) := hye.odd_add hxo
        right; right; left
        exact ⟨hx0, hy0, hodd⟩
      · by_cases habs : x.natAbs = y.natAbs
        · right; left
          have hcopself : Nat.Coprime x.natAbs x.natAbs := by
            simpa [habs] using hprim
          have hone : x.natAbs = 1 := (Nat.coprime_self x.natAbs).mp hcopself
          have hyone : y.natAbs = 1 := by omega
          have hx : x = 1 ∨ x = -1 := Int.natAbs_eq_iff.mp hone
          have hy : y = 1 ∨ y = -1 := Int.natAbs_eq_iff.mp hyone
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [mem_diagSet_iff]
        · right; right; right
          exact ⟨hx0, hy0, habs, hxo, hyo⟩

lemma parts_disjoint (N : ℕ) :
    Disjoint (axisPart N) (diagPart N) ∧
    Disjoint (axisPart N) (interiorOppPart N) ∧
    Disjoint (axisPart N) (oddOddInteriorPart N) ∧
    Disjoint (diagPart N) (interiorOppPart N) ∧
    Disjoint (diagPart N) (oddOddInteriorPart N) ∧
    Disjoint (interiorOppPart N) (oddOddInteriorPart N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_axisPart] at hp1
    rw [mem_diagPart] at hp2
    rcases mem_axisSet_iff p |>.mp hp1.2.2 with h | h | h | h <;>
      rcases mem_diagSet_iff p |>.mp hp2.2.2 with g | g | g | g <;>
      rcases h with ⟨a,b⟩ <;> rcases g with ⟨c,d⟩ <;> simp_all
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_axisPart] at hp1
    rw [mem_interiorOppPart] at hp2
    rcases mem_axisSet_iff p |>.mp hp1.2.2 with h | h | h | h <;>
      rcases h with ⟨a,b⟩ <;> simp only [InteriorOpp] at hp2 <;> simp_all
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_axisPart] at hp1
    rw [mem_oddOddInteriorPart] at hp2
    rcases mem_axisSet_iff p |>.mp hp1.2.2 with h | h | h | h <;>
      rcases h with ⟨a,b⟩ <;> simp only [OddOddInterior] at hp2 <;> simp_all
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_diagPart] at hp1
    rw [mem_interiorOppPart] at hp2
    rcases mem_diagSet_iff p |>.mp hp1.2.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      (simp only [InteriorOpp] at hp2; rw [h1, h2] at hp2; rcases hp2.2.2.2.2 with ⟨k,hk⟩; omega)
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_diagPart] at hp1
    rw [mem_oddOddInteriorPart] at hp2
    rcases mem_diagSet_iff p |>.mp hp1.2.2 with h | h | h | h <;>
      rcases h with ⟨a,b⟩ <;> simp only [OddOddInterior] at hp2 <;> simp_all
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_interiorOppPart] at hp1
    rw [mem_oddOddInteriorPart] at hp2
    obtain ⟨_, _, hoddsum⟩ := hp1.2.2
    obtain ⟨_, _, _, hodd1, hodd2⟩ := hp2.2.2
    have heven : Even (p.1 + p.2) := hodd1.add_odd hodd2
    rcases hoddsum with ⟨k, hk⟩
    rcases heven with ⟨l, hl⟩
    omega

lemma axisSet_props {p : GaussPt} (hp : p ∈ axisSet) :
    gaussNorm p = 1 ∧ IsPrimitive p := by
  rcases p with ⟨x, y⟩
  simp only [mem_axisSet_iff] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [gaussNorm, IsPrimitive]

lemma diagSet_props {p : GaussPt} (hp : p ∈ diagSet) :
    gaussNorm p = 2 ∧ IsPrimitive p := by
  rcases p with ⟨x, y⟩
  simp only [mem_diagSet_iff] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [gaussNorm, IsPrimitive]

lemma axisPart_eq (N : ℕ) : axisPart N = if N = 1 then axisSet else ∅ := by
  classical
  ext p
  by_cases hN : N = 1
  · rw [if_pos hN]
    constructor
    · intro hp
      exact (mem_axisPart.mp hp).2.2
    · intro hp
      rw [mem_axisPart]
      have hp' := axisSet_props hp
      exact ⟨by rw [hp'.1, hN], hp'.2, hp⟩
  · rw [if_neg hN]
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    rw [mem_axisPart] at hp
    have hp' := axisSet_props hp.2.2
    apply hN
    rw [← hp.1, hp'.1]

lemma diagPart_eq (N : ℕ) : diagPart N = if N = 2 then diagSet else ∅ := by
  classical
  ext p
  by_cases hN : N = 2
  · rw [if_pos hN]
    constructor
    · intro hp
      exact (mem_diagPart.mp hp).2.2
    · intro hp
      rw [mem_diagPart]
      have hp' := diagSet_props hp
      exact ⟨by rw [hp'.1, hN], hp'.2, hp⟩
  · rw [if_neg hN]
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    rw [mem_diagPart] at hp
    have hp' := diagSet_props hp.2.2
    apply hN
    rw [← hp.1, hp'.1]

lemma axisPart_card (N : ℕ) : (axisPart N).card = if N = 1 then 4 else 0 := by
  rw [axisPart_eq]
  split_ifs
  · exact axisSet_card
  · simp

lemma diagPart_card (N : ℕ) : (diagPart N).card = if N = 2 then 4 else 0 := by
  rw [diagPart_eq]
  split_ifs
  · exact diagSet_card
  · simp

lemma primSet_eq_parts (N : ℕ) :
    primSet N = axisPart N ∪ diagPart N ∪ interiorOppPart N ∪ oddOddInteriorPart N := by
  ext p
  constructor
  · intro hp
    have hnorm := (mem_primSet.mp hp).1
    have hprim := (mem_primSet.mp hp).2
    rcases mem_primSet_cases hp with h | h | h | h
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      exact mem_axisPart.mpr ⟨hnorm, hprim, h⟩
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      right
      exact mem_diagPart.mpr ⟨hnorm, hprim, h⟩
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      right
      exact mem_interiorOppPart.mpr ⟨hnorm, hprim, h⟩
    · rw [Finset.mem_union]
      right
      exact mem_oddOddInteriorPart.mpr ⟨hnorm, hprim, h⟩
  · intro hp
    simp only [Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact mem_primSet.mpr ⟨(mem_axisPart.mp h).1, (mem_axisPart.mp h).2.1⟩
    · exact mem_primSet.mpr ⟨(mem_diagPart.mp h).1, (mem_diagPart.mp h).2.1⟩
    · exact mem_primSet.mpr ⟨(mem_interiorOppPart.mp h).1, (mem_interiorOppPart.mp h).2.1⟩
    · exact mem_primSet.mpr ⟨(mem_oddOddInteriorPart.mp h).1, (mem_oddOddInteriorPart.mp h).2.1⟩

lemma primSet_card_eq_sum_parts (N : ℕ) :
    (primSet N).card = (axisPart N).card + (diagPart N).card +
      (interiorOppPart N).card + (oddOddInteriorPart N).card := by
  rw [primSet_eq_parts]
  obtain ⟨h_ax_diag, h_ax_int, h_ax_odd, h_diag_int, h_diag_odd, h_int_odd⟩ :=
    parts_disjoint N
  have h1 : Disjoint ((axisPart N ∪ diagPart N) ∪ interiorOppPart N)
      (oddOddInteriorPart N) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, h_int_odd⟩
    rw [Finset.disjoint_union_left]
    exact ⟨h_ax_odd, h_diag_odd⟩
  rw [Finset.card_union_of_disjoint h1]
  have h2 : Disjoint (axisPart N ∪ diagPart N) (interiorOppPart N) := by
    rw [Finset.disjoint_union_left]
    exact ⟨h_ax_int, h_diag_int⟩
  rw [Finset.card_union_of_disjoint h2]
  rw [Finset.card_union_of_disjoint h_ax_diag]

lemma boundary_partition_counts (N : ℕ) :
    (primSet N).card = (if N = 1 then 4 else 0) + (if N = 2 then 4 else 0) +
      8 * (treeSet N).card +
      (if 2 ∣ N then 8 * (treeSet (N / 2)).card else 0) := by
  rw [primSet_card_eq_sum_parts, axisPart_card, diagPart_card,
    interiorOppPart_card N]
  by_cases h2 : 2 ∣ N
  · rw [oddOddInteriorPart_card N, if_pos h2, if_pos h2]
    rw [interiorOppPart_card (N / 2)]
  · rw [oddOddInteriorPart_card N, if_neg h2, if_neg h2]

noncomputable def primCoeff (N : ℕ) : ℚ := ((primSet N).card : ℚ)

noncomputable def treeCoeff (N : ℕ) : ℚ := ((treeSet N).card : ℚ)

/-- Multiplication by `2^{-s}` in coefficient form: insert a factor of `2` in the norm. -/
def scaleTwo (f : ℕ → ℚ) : ℕ → ℚ := fun N => if 2 ∣ N then f (N / 2) else 0

/-- The coefficient sequence of the constant `1`. -/
def deltaAt (n : ℕ) : ℕ → ℚ := fun N => if N = n then 1 else 0

theorem boundary_partition_coeff (N : ℕ) :
    primCoeff N = (if N = 1 then (4 : ℚ) else 0) +
      (if N = 2 then (4 : ℚ) else 0) + 8 * treeCoeff N +
      8 * scaleTwo treeCoeff N := by
  have h := boundary_partition_counts N
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at hq
  simp only [primCoeff, treeCoeff, scaleTwo]
  rw [show ((primSet N).card : ℚ) = _ from hq]
  by_cases h1 : N = 1 <;> by_cases h2 : N = 2 <;> by_cases hd : 2 ∣ N <;>
    simp [h1, h2, hd]

/-- The formal Dirichlet-series coefficient identity
`Z_prim = 4 + 4*2^{-s} + 8*(1+2^{-s})*Z_T` in the coefficient ring `ℕ → ℚ`. -/
theorem boundary_partition_formal_dirichlet :
    primCoeff = (4 : ℚ) • deltaAt 1 + 4 • deltaAt 2 +
      8 • treeCoeff + 8 • scaleTwo treeCoeff := by
  funext N
  rw [boundary_partition_coeff N]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, deltaAt]
  by_cases h1 : N = 1 <;> by_cases h2 : N = 2 <;> simp [h1, h2]

end BerggrenZeta
