import Mathlib

/-!
# Convergence of the height Dirichlet series on the parabolic submonoid `{A,C}*`

For the Berggren seed pair `(m,n)` with height `c = m^2 + n^2`, the two parabolic
generators act by `M_A = [[2,-1],[1,0]]` and `M_C = [[1,2],[0,1]]` (the induced action
on the Euclidean seed pair; the corresponding 3x3 Berggren matrices are recorded below).
`state w = M_w (2,1)` and `height w = c(w)` are defined for every word `w` over `{A,C}`.

The main theorem `parabolic_height_summable` proves absolute convergence of
`∑_w c(w)^(-19/20)` over all words in `{A,C}*` (including the empty word) by an
explicit run-length majorant and Cauchy condensation; the Round-26 bound `49/50`
is retained as `parabolic_height_summable_49_50`.  All bounds are rational and
checked by `norm_num`/`omega`; no analytic number theory is assumed.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open Filter Finset

namespace BerggrenZeta.Parabolic

abbrev Z2 := ℤ × ℤ

def gen : Bool → Z2 → Z2
  | true, (m, n) => (2*m - n, m)
  | false, (m, n) => (m + 2*n, n)

/-- 2x2 Euclidean seed matrices for the parabolic generators: A(m,n)=(2m-n,m),
C(m,n)=(m+2n,n). -/
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; 1, 0]
def matC : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]

/-- The coresponding 3x3 Berggren matrices from the paper (recorded for reference). -/
def berggrenA3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, -2, 2; 2, -1, 2; 2, -2, 3]
def berggrenC3 : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 2, 2; -2, 1, 2; -2, 2, 3]

def matVec (M : Matrix (Fin 2) (Fin 2) ℤ) (s : Z2) : Z2 :=
  (M 0 0 * s.1 + M 0 1 * s.2, M 1 0 * s.1 + M 1 1 * s.2)

lemma gen_true_eq_matA (s : Z2) : gen true s = matVec matA s := by
  rcases s with ⟨m, n⟩
  simp [gen, matA, matVec]
  ring

lemma gen_false_eq_matC (s : Z2) : gen false s = matVec matC s := by
  rcases s with ⟨m, n⟩
  simp [gen, matC, matVec]

def applyRun (b : Bool) (ℓ : ℕ) (s : Z2) : Z2 :=
  (List.replicate ℓ b).foldl (fun s b => gen b s) s

@[simp] lemma applyRun_zero (b) (s : Z2) : applyRun b 0 s = s := rfl

lemma applyRun_succ (b) (ℓ : ℕ) (s : Z2) :
    applyRun b (ℓ + 1) s = gen b (applyRun b ℓ s) := by
  unfold applyRun
  rw [List.replicate_succ']
  simp [List.foldl_append]

lemma applyRun_A_formula (ℓ : ℕ) (s : Z2) :
    applyRun true ℓ s = (s.1 + (ℓ : ℤ)*(s.1 - s.2), s.2 + (ℓ : ℤ)*(s.1 - s.2)) := by
  induction ℓ generalizing s with
  | zero => simp
  | succ ℓ ih =>
      rw [applyRun_succ, ih s]
      simp only [gen]
      push_cast
      ring_nf

lemma applyRun_C_formula (ℓ : ℕ) (s : Z2) :
    applyRun false ℓ s = (s.1 + 2*(ℓ : ℤ)*s.2, s.2) := by
  induction ℓ generalizing s with
  | zero => simp
  | succ ℓ ih =>
      rw [applyRun_succ, ih s]
      simp only [gen]
      push_cast
      ring_nf

def Pos (s : Z2) : Prop := 0 < s.1 ∧ 0 < s.2 ∧ s.2 < s.1
def High (s : Z2) : Prop := Pos s ∧ s.1 ≤ 2*s.2
def Low (s : Z2) : Prop := Pos s ∧ 3*s.2 ≤ s.1

lemma gen_pos {b : Bool} {s : Z2} (h : Pos s) : Pos (gen b s) := by
  rcases h with ⟨h1,h2,h3⟩
  cases b with
  | false =>
      simp only [gen]
      exact ⟨by omega, h2, by omega⟩
  | true =>
      simp only [gen]
      exact ⟨by omega, h1, by omega⟩

lemma applyRun_pos {b : Bool} {s : Z2} (ℓ : ℕ) (h : Pos s) : Pos (applyRun b ℓ s) := by
  induction ℓ with
  | zero => simpa using h
  | succ ℓ ih => rw [applyRun_succ]; exact gen_pos ih

def seed : Z2 := (2,1)
lemma seed_pos : Pos seed := by simp [seed, Pos]
lemma seed_high : High seed := by simp [seed, High, Pos]

lemma applyRun_A_after {s : Z2} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : Pos s) :
    High (applyRun true ℓ s) := by
  rcases h with ⟨hm, hn, hmn⟩
  rw [applyRun_A_formula]
  have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hd : 0 < s.1 - s.2 := by omega
  have hdn : 0 ≤ ((ℓ : ℤ) - 1) * (s.1 - s.2) :=
    mul_nonneg (by omega) (le_of_lt hd)
  have hdn2 : 0 ≤ (ℓ : ℤ) * (s.1 - s.2) := mul_nonneg (by omega) (le_of_lt hd)
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩

lemma applyRun_C_after {s : Z2} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : Pos s) :
    Low (applyRun false ℓ s) := by
  rcases h with ⟨hm, hn, hmn⟩
  rw [applyRun_C_formula]
  have hℓz : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hprod : 0 ≤ (ℓ : ℤ) * s.2 := mul_nonneg (by omega) (le_of_lt hn)
  have hprod2 : 0 ≤ ((ℓ : ℤ) - 1) * s.2 := mul_nonneg (by omega) (le_of_lt hn)
  refine ⟨⟨by nlinarith, hn, by nlinarith⟩, by nlinarith⟩

lemma applyRun_A_coord_low {s : Z2} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : Low s) :
    (s.1 : ℝ) * (1 + 2*(ℓ:ℝ)/3) ≤ ((applyRun true ℓ s).1 : ℝ) := by
  rcases h with ⟨hpos, hlow⟩
  rcases hpos with ⟨hm, hn, hmn⟩
  rw [applyRun_A_formula]
  have hmR : (0:ℝ) < (s.1 : ℝ) := by exact_mod_cast hm
  have hlowR : (3:ℝ) * (s.2 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hlow
  have hℓR : (0:ℝ) ≤ (ℓ:ℝ) := by positivity
  have hdiffR : (s.1 : ℝ) - (s.2 : ℝ) ≥ 2*(s.1:ℝ)/3 := by linarith
  have hcast : (((s.1 + (ℓ : ℤ)*(s.1 - s.2) : ℤ) : ℝ)) =
      (s.1 : ℝ) + (ℓ : ℝ) * ((s.1 : ℝ) - (s.2 : ℝ)) := by push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg hℓR (sub_nonneg.mpr hdiffR)]

lemma applyRun_C_coord_high {s : Z2} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : High s) :
    (s.1 : ℝ) * (1 + (ℓ:ℝ)) ≤ ((applyRun false ℓ s).1 : ℝ) := by
  rcases h with ⟨hpos, hhigh⟩
  rcases hpos with ⟨hm, hn, hmn⟩
  rw [applyRun_C_formula]
  have hmR : (0:ℝ) < (s.1 : ℝ) := by exact_mod_cast hm
  have hnR : (0:ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast (le_of_lt hn)
  have hhighR : (s.1:ℝ) ≤ 2*(s.2:ℝ) := by exact_mod_cast hhigh
  have hℓR : (0:ℝ) ≤ (ℓ:ℝ) := by positivity
  have hcast : (((s.1 + 2*(ℓ : ℤ)*s.2 : ℤ) : ℝ)) =
      (s.1 : ℝ) + 2 * (ℓ : ℝ) * (s.2 : ℝ) := by push_cast; ring
  rw [hcast]
  have hgap : 0 ≤ 2*(s.2:ℝ) - (s.1:ℝ) := by linarith
  nlinarith [mul_nonneg hℓR (le_of_lt hmR), mul_nonneg hℓR hgap]

def runsOf (w : List Bool) : List (Bool × ℕ) :=
  (w.splitBy (fun x y : Bool => decide (x = y))).map (fun r => (r.headD false, r.length))

def expandRuns (rs : List (Bool × ℕ)) : List Bool :=
  (rs.map (fun p => List.replicate p.2 p.1)).flatten

lemma run_const_of_mem_split {w : List Bool} {r : List Bool}
    (h : r ∈ w.splitBy (fun x y : Bool => decide (x = y))) :
    r = List.replicate r.length (r.headD false) := by
  have hchainB := List.isChain_of_mem_splitBy (r := fun x y : Bool => decide (x = y)) (l := w) h
  have hiff : List.IsChain (fun x y => (decide (x = y) : Bool) = true) r ↔ r.IsChain (· = ·) :=
    List.IsChain.iff (fun a b => by simp)
  have hchain : r.IsChain (· = ·) := hiff.mp hchainB
  cases r with
  | nil => rfl
  | cons a t =>
      have hrep : t = List.replicate t.length a :=
        (List.isChain_cons_eq_iff_eq_replicate).mp hchain
      rw [List.length_cons]
      change a :: t = List.replicate (t.length + 1) a
      rw [List.replicate_succ, hrep]
      simp

lemma mem_runsOf {w : List Bool} {p : Bool × ℕ} (hp : p ∈ runsOf w) : 1 ≤ p.2 := by
  rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
  have hne : r ≠ [] := List.ne_nil_of_mem_splitBy hr
  cases r with
  | nil => contradiction
  | cons a t => simp

lemma eq_headD_of_mem_split {w : List Bool} {r : List Bool}
    (h : r ∈ w.splitBy (fun x y : Bool => decide (x = y)))
    {x : Bool} (hx : x ∈ r) : x = r.headD false := by
  have hc := run_const_of_mem_split h
  rw [hc] at hx
  exact (List.mem_replicate.mp hx).2

lemma headD_eq_getLast_of_mem_split {w : List Bool} {r : List Bool}
    (h : r ∈ w.splitBy (fun x y : Bool => decide (x = y))) (hr : r ≠ []) :
    r.headD false = r.getLast hr := by
  symm
  exact eq_headD_of_mem_split h (List.getLast_mem hr)

lemma headD_eq_head_of_mem_split {w : List Bool} {r : List Bool}
    (h : r ∈ w.splitBy (fun x y : Bool => decide (x = y))) (hr : r ≠ []) :
    r.headD false = r.head hr := by
  symm
  exact eq_headD_of_mem_split h (List.head_mem hr)

lemma expandRuns_runsOf (w : List Bool) : expandRuns (runsOf w) = w := by
  unfold expandRuns runsOf
  rw [List.map_map]
  have hmap : (w.splitBy (fun x y : Bool => decide (x = y))).map
      ((fun p : Bool × ℕ => List.replicate p.2 p.1) ∘
        (fun r : List Bool => (r.headD false, r.length)))
      = (w.splitBy (fun x y : Bool => decide (x = y))).map
          (fun r : List Bool => List.replicate r.length (r.headD false)) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
  rw [hmap]
  have hmap2 : (w.splitBy (fun x y : Bool => decide (x = y))).map
      (fun r : List Bool => List.replicate r.length (r.headD false))
      = w.splitBy (fun x y : Bool => decide (x = y)) := by
    simpa using (List.map_congr_left (fun r hr => run_const_of_mem_split hr)).symm
  rw [hmap2, List.flatten_splitBy]

def wordState (w : List Bool) : Z2 := w.foldl (fun s b => gen b s) seed

def height (w : List Bool) : ℝ :=
  let s := wordState w
  ((s.1 : ℝ)^2 + (s.2 : ℝ)^2)

def runFold (rs : List (Bool × ℕ)) (s : Z2) : Z2 :=
  rs.foldl (fun s p => applyRun p.1 p.2 s) s

lemma foldl_expandRuns (rs : List (Bool × ℕ)) (s : Z2) :
    (expandRuns rs).foldl (fun s b => gen b s) s = runFold rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons p t ih =>
      rcases p with ⟨b, ℓ⟩
      have hexp : expandRuns ((b, ℓ) :: t) = List.replicate ℓ b ++ expandRuns t := by
        simp [expandRuns]
      rw [hexp, List.foldl_append]
      change (expandRuns t).foldl (fun s b => gen b s) (applyRun b ℓ s) =
        runFold t (applyRun b ℓ s)
      exact ih (applyRun b ℓ s)

lemma wordState_expandRuns (rs : List (Bool × ℕ)) :
    wordState (expandRuns rs) = runFold rs seed := by
  unfold wordState
  exact foldl_expandRuns rs seed

def AltFrom (prev : Bool) : List (Bool × ℕ) → Prop
  | [] => True
  | (b, ℓ) :: t => b ≠ prev ∧ 1 ≤ ℓ ∧ AltFrom b t

def AltRuns : List (Bool × ℕ) → Prop
  | [] => True
  | p :: t => 1 ≤ p.2 ∧ AltFrom p.1 t

lemma altFrom_of_chain {p : Bool × ℕ} {t : List (Bool × ℕ)}
    (hchain : (p :: t).IsChain (fun x y : Bool × ℕ => x.1 ≠ y.1))
    (hlen : ∀ q ∈ t, 1 ≤ q.2) : AltFrom p.1 t := by
  induction t generalizing p with
  | nil => simp [AltFrom]
  | cons q u ih =>
      have hpq : p.1 ≠ q.1 := by
        have h := hchain
        rw [List.isChain_cons_cons] at h
        exact h.1
      have hqu : (q :: u).IsChain (fun x y : Bool × ℕ => x.1 ≠ y.1) := by
        have h := hchain
        rw [List.isChain_cons_cons] at h
        exact h.2
      have hqlen : 1 ≤ q.2 := hlen q List.mem_cons_self
      have hu : ∀ r ∈ u, 1 ≤ r.2 := fun r hr => hlen r (List.mem_cons_of_mem q hr)
      exact ⟨Ne.symm hpq, hqlen, ih hqu hu⟩

lemma runsOf_alt {w : List Bool} : AltRuns (runsOf w) := by
  let rel : Bool → Bool → Bool := fun x y => decide (x = y)
  let S := w.splitBy rel
  have hC := List.isChain_getLast_head_splitBy rel w
  -- show S.IsChain headD differ
  have hChe : S.IsChain (fun a b => a.headD false ≠ b.headD false) := by
    refine hC.imp_of_mem_imp ?_
    intro a b ha hb hrel
    rcases hrel with ⟨hla, hlb, hfalse⟩
    have hane : a ≠ [] := List.ne_nil_of_mem_splitBy ha
    have hbne : b ≠ [] := List.ne_nil_of_mem_splitBy hb
    have hne : a.getLast hla ≠ b.head hlb := by
      intro heq
      have : rel (a.getLast hla) (b.head hlb) = true := by simp [rel, heq]
      rw [this] at hfalse
      simp at hfalse
    intro hhead
    apply hne
    rw [← headD_eq_getLast_of_mem_split ha hane,
        ← headD_eq_head_of_mem_split hb hbne, hhead]
  -- map pairs head relation
  have hmapchain : (runsOf w).IsChain (fun p q : Bool × ℕ => p.1 ≠ q.1) := by
    unfold runsOf
    refine List.isChain_map_of_isChain (R := fun a b : List Bool => a.headD false ≠ b.headD false)
      (S := fun p q : Bool × ℕ => p.1 ≠ q.1) (f := fun r => (r.headD false, r.length)) ?_ hChe
    intro a b hab
    exact hab
  -- convert IsChain to AltRuns
  cases h : runsOf w with
  | nil => simp [AltRuns]
  | cons p t =>
      have hp : 1 ≤ p.2 := by
        have hmem : p ∈ runsOf w := by rw [h]; exact List.mem_cons_self ..
        exact mem_runsOf hmem
      have hchain' : (p :: t).IsChain (fun x y : Bool × ℕ => x.1 ≠ y.1) := by
        rw [← h]; exact hmapchain
      have hlen : ∀ q ∈ t, 1 ≤ q.2 := by
        intro q hq
        have hmem : q ∈ runsOf w := by rw [h]; exact List.mem_cons_of_mem p hq
        exact mem_runsOf hmem
      exact ⟨hp, altFrom_of_chain hchain' hlen⟩

noncomputable def pp : ℝ := 19/10
noncomputable def ssig : ℝ := 19/20
lemma two_ssig : (2:ℝ) * ssig = pp := by unfold ssig pp; norm_num
lemma pp_pos : 0 < pp := by unfold pp; norm_num
lemma rpow_neg_pp_le {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B)
    (h : 1 ≤ B ^ 10 * x ^ 19) : x ^ (-pp) ≤ B := by
  have hx19 : 0 < x ^ 19 := pow_pos hx 19
  have hxpow : 0 < x ^ (-pp) := Real.rpow_pos_of_pos hx _
  have hle : (x ^ (-pp)) ^ 10 ≤ B ^ 10 := by
    have hxq : (x ^ (-pp)) ^ 10 = 1 / x ^ 19 := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hx.le]
      have hpexp : -pp * ((10 : ℕ) : ℝ) = (-19 : ℝ) := by
        unfold pp; norm_num
      rw [hpexp, Real.rpow_neg hx.le]
      simp
    rw [hxq, div_le_iff₀ hx19]
    linarith
  exact (pow_le_pow_iff_left₀ (le_of_lt hxpow) hB (by norm_num : 10 ≠ 0)).mp hle

noncomputable def factorNext (b : Bool) (ℓ : ℕ) : ℝ :=
  if b then 1 + 2*(ℓ:ℝ)/3 else 1 + (ℓ:ℝ)

noncomputable def wA (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (1 + 2*(ℓ:ℝ)/3) ^ (-pp)

noncomputable def wC (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (1 + (ℓ:ℝ)) ^ (-pp)

noncomputable def runWeight (p : Bool × ℕ) : ℝ :=
  if p.1 then wA p.2 else wC p.2

noncomputable def factorFirst (b : Bool) (ℓ : ℕ) : ℝ :=
  if b then 1 + (ℓ:ℝ)/2 else 1 + (ℓ:ℝ)

def After (b : Bool) (s : Z2) : Prop :=
  if b then High s else Low s

lemma factorNext_pos (b : Bool) (ℓ : ℕ) : 0 < factorNext b ℓ := by
  unfold factorNext
  cases b <;> simp <;> positivity

lemma runWeight_nonneg (p : Bool × ℕ) : 0 ≤ runWeight p := by
  unfold runWeight wA wC
  cases p with
  | mk b ℓ =>
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
      · split_ifs <;> [positivity; positivity]
      · split_ifs <;> [positivity; positivity]

lemma coord_bound_of_after_ne {prev b : Bool} {s : Z2} {ℓ : ℕ}
    (hb : b ≠ prev) (hℓ : 1 ≤ ℓ) (h : After prev s) :
    (s.1 : ℝ) * factorNext b ℓ ≤ ((applyRun b ℓ s).1 : ℝ) := by
  cases prev <;> cases b <;> simp_all [After, factorNext]
  · simpa [factorNext] using applyRun_A_coord_low ℓ hℓ h
  · simpa [factorNext] using applyRun_C_coord_high ℓ hℓ h

lemma after_applyRun {b : Bool} {s : Z2} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : Pos s) :
    After b (applyRun b ℓ s) := by
  cases b with
  | false => simpa [After] using applyRun_C_after ℓ hℓ h
  | true => simpa [After] using applyRun_A_after ℓ hℓ h

lemma altFrom_m_bound {prev : Bool} {rs : List (Bool × ℕ)} {s : Z2}
    (hpos : Pos s) (hafter : After prev s) (halt : AltFrom prev rs) :
    ((runFold rs s).1 : ℝ) ^ (-pp) ≤
      ((s.1 : ℝ) ^ (-pp)) * (rs.map runWeight).prod := by
  induction rs generalizing prev s with
  | nil =>
      simp [runFold]
  | cons p t ih =>
      rcases p with ⟨b, ℓ⟩
      rcases halt with ⟨hne, hℓ, ht⟩
      let s1 := applyRun b ℓ s
      have hpos1 : Pos s1 := applyRun_pos ℓ hpos
      have hafter1 : After b s1 := after_applyRun hℓ hpos
      have hcoord : (s.1 : ℝ) * factorNext b ℓ ≤ (s1.1 : ℝ) :=
        coord_bound_of_after_ne hne hℓ hafter
      have hmpos : (0:ℝ) < (s.1 : ℝ) := by exact_mod_cast hpos.1
      have hfpos : (0:ℝ) < factorNext b ℓ := factorNext_pos b ℓ
      have hs1pos : (0:ℝ) < (s1.1 : ℝ) := by exact_mod_cast hpos1.1
      have hpowcoord : ((s1.1 : ℝ) ^ (-pp)) ≤ ((s.1 : ℝ) * factorNext b ℓ) ^ (-pp) := by
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hmpos hfpos) hcoord (by linarith [pp_pos])
      have hmul : ((s.1 : ℝ) * factorNext b ℓ) ^ (-pp) =
          ((s.1 : ℝ) ^ (-pp)) * (factorNext b ℓ) ^ (-pp) := by
        rw [Real.mul_rpow (le_of_lt hmpos) (le_of_lt hfpos)]
      have hweighteq : (factorNext b ℓ) ^ (-pp) = if b then wA ℓ else wC ℓ := by
        cases b with
        | true =>
            simp only [factorNext, if_true, runWeight, wA]
            have hℓne : ℓ ≠ 0 := by omega
            simp [hℓne]
        | false =>
            simp only [factorNext, if_false, wC, Bool.false_eq_true]
            have hℓne : ℓ ≠ 0 := by omega
            simp [hℓne]
      have hrec := ih hpos1 hafter1 ht
      have hs1_nonneg : 0 ≤ (s1.1 : ℝ) ^ (-pp) := by positivity
      have hprod_nonneg : 0 ≤ (t.map runWeight).prod :=
        List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨q, _, rfl⟩; exact runWeight_nonneg q)
      calc
        ((runFold ((b, ℓ) :: t) s).1 : ℝ) ^ (-pp)
            = ((runFold t s1).1 : ℝ) ^ (-pp) := rfl
        _ ≤ ((s1.1 : ℝ) ^ (-pp)) * (t.map runWeight).prod := hrec
        _ ≤ (((s.1 : ℝ) * factorNext b ℓ) ^ (-pp)) * (t.map runWeight).prod :=
              mul_le_mul_of_nonneg_right hpowcoord hprod_nonneg
        _ = ((s.1 : ℝ) ^ (-pp)) *
              ((if b then wA ℓ else wC ℓ) * (t.map runWeight).prod) := by rw [hmul, hweighteq]; ring
        _ = ((s.1 : ℝ) ^ (-pp)) *
              ((((b, ℓ) :: t).map runWeight).prod) := by
              simp only [List.map_cons, List.prod_cons, runWeight]

def heightR (s : Z2) : ℝ := (s.1 : ℝ)^2 + (s.2 : ℝ)^2

lemma height_eq_heightR (w : List Bool) : height w = heightR (wordState w) := rfl

lemma first_run_m_bound (b : Bool) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (((applyRun b ℓ seed).1 : ℤ) : ℝ) ^ (-pp) ≤ runWeight (b, ℓ) := by
  have hℓne : ℓ ≠ 0 := by omega
  cases b with
  | true =>
      rw [applyRun_A_formula]
      simp only [seed, runWeight, if_true, wA, hℓne, if_false]
      have hxpos : (0:ℝ) < 1 + 2*(ℓ:ℝ)/3 := by positivity
      have hxy : 1 + 2*(ℓ:ℝ)/3 ≤ ((2 + (ℓ : ℤ) : ℤ) : ℝ) := by
        push_cast; nlinarith [show (1:ℝ) ≤ (ℓ:ℝ) by exact_mod_cast hℓ]
      have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
      have := Real.rpow_le_rpow_of_nonpos hxpos hxy hneg
      convert this using 2
      push_cast; ring_nf
  | false =>
      rw [applyRun_C_formula]
      simp only [seed, runWeight, Bool.false_eq_true, if_false, wC, hℓne]
      have hxpos : (0:ℝ) < 1 + (ℓ:ℝ) := by positivity
      have hxy : 1 + (ℓ:ℝ) ≤ ((2 + 2*(ℓ : ℤ)*1 : ℤ) : ℝ) := by
        push_cast; nlinarith [show (1:ℝ) ≤ (ℓ:ℝ) by exact_mod_cast hℓ]
      have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
      have := Real.rpow_le_rpow_of_nonpos hxpos hxy hneg
      convert this using 2

lemma runFold_pos (rs : List (Bool × ℕ)) {s : Z2} (h : Pos s) : Pos (runFold rs s) := by
  induction rs generalizing s with
  | nil => simpa [runFold] using h
  | cons p t ih =>
      rcases p with ⟨b, ℓ⟩
      have h1 : Pos (applyRun b ℓ s) := applyRun_pos ℓ h
      simpa [runFold] using ih h1

lemma height_rpow_le_runProd {rs : List (Bool × ℕ)} (halt : AltRuns rs) (hne : rs ≠ []) :
    (heightR (runFold rs seed)) ^ (-ssig) ≤ (rs.map runWeight).prod := by
  cases rs with
  | nil => contradiction
  | cons p0 tail =>
      rcases p0 with ⟨b0, ℓ0⟩
      rcases halt with ⟨hℓ0, halt_tail⟩
      let s1 := applyRun b0 ℓ0 seed
      have hs1pos : Pos s1 := applyRun_pos ℓ0 seed_pos
      have hs1after : After b0 s1 := after_applyRun hℓ0 seed_pos
      have hfirst : (s1.1 : ℝ) ^ (-pp) ≤ runWeight (b0, ℓ0) := by
        exact first_run_m_bound b0 ℓ0 hℓ0
      have hrec : ((runFold tail s1).1 : ℝ) ^ (-pp) ≤
          ((s1.1 : ℝ) ^ (-pp)) * (tail.map runWeight).prod :=
        altFrom_m_bound hs1pos hs1after halt_tail
      have hprod_nonneg : 0 ≤ (tail.map runWeight).prod :=
        List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨q, _, rfl⟩; exact runWeight_nonneg q)
      have hrunfold : runFold ((b0, ℓ0) :: tail) seed = runFold tail s1 := by
        simp [runFold, s1]
      have hm_bound : ((runFold tail s1).1 : ℝ) ^ (-pp) ≤
          (runWeight (b0, ℓ0)) * (tail.map runWeight).prod := by
        calc
          ((runFold tail s1).1 : ℝ) ^ (-pp)
              ≤ ((s1.1 : ℝ) ^ (-pp)) * (tail.map runWeight).prod := hrec
          _ ≤ (runWeight (b0, ℓ0)) * (tail.map runWeight).prod :=
                mul_le_mul_of_nonneg_right hfirst hprod_nonneg
      have hprod_eq : (runWeight (b0, ℓ0)) * (tail.map runWeight).prod =
          ((((b0, ℓ0) :: tail).map runWeight).prod) := by
        simp only [List.map_cons, List.prod_cons]
      have hfold_pos : Pos (runFold ((b0, ℓ0) :: tail) seed) := runFold_pos _ seed_pos
      have hm_pos : (0:ℝ) < ((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ) := by
        exact_mod_cast hfold_pos.1
      have hm2_pos : (0:ℝ) < (((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)^2) := by positivity
      have hheight_ge : (((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)^2) ≤
          heightR (runFold ((b0, ℓ0) :: tail) seed) := by
        unfold heightR
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hnegssig : -ssig ≤ 0 := neg_nonpos.mpr (le_of_lt (by unfold ssig; norm_num))
      have hheight_pow : (heightR (runFold ((b0, ℓ0) :: tail) seed)) ^ (-ssig) ≤
          ((((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)^2)) ^ (-ssig) :=
        Real.rpow_le_rpow_of_nonpos hm2_pos hheight_ge hnegssig
      have hsquare_pow : ((((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)^2)) ^ (-ssig) =
          (((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)) ^ (-pp) := by
        rw [← Real.rpow_natCast (x := ((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)) (n := 2)]
        rw [← Real.rpow_mul (le_of_lt hm_pos)]
        congr 1
        unfold pp ssig
        norm_num
      calc
        (heightR (runFold ((b0, ℓ0) :: tail) seed)) ^ (-ssig)
            ≤ ((((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)^2)) ^ (-ssig) := hheight_pow
        _ = (((runFold ((b0, ℓ0) :: tail) seed).1 : ℝ)) ^ (-pp) := hsquare_pow
        _ = ((runFold tail s1).1 : ℝ) ^ (-pp) := by rw [hrunfold]
        _ ≤ (runWeight (b0, ℓ0)) * (tail.map runWeight).prod := hm_bound
        _ = ((((b0, ℓ0) :: tail).map runWeight).prod) := hprod_eq

lemma two_rpow_le_q : (2 : ℝ) ^ (1 - pp) ≤ (27/50 : ℝ) := by
  have hleftpos : 0 ≤ (2 : ℝ) ^ (1 - pp) := by positivity
  have hqpos : 0 ≤ (27/50 : ℝ) := by norm_num
  have hpowle : ((2 : ℝ) ^ (1 - pp)) ^ 10 ≤ (27/50 : ℝ) ^ 10 := by
    have heq : ((2 : ℝ) ^ (1 - pp)) ^ 10 = (2 : ℝ) ^ (-9 : ℝ) := by
      rw [← Real.rpow_natCast (x := (2 : ℝ) ^ (1 - pp)) (n := 10)]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      unfold pp; norm_num
    rw [heq, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ (9 : ℝ) = (2 : ℝ) ^ 9 := Real.rpow_natCast 2 9
    rw [h2, inv_eq_one_div, div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^9)]
    norm_num [div_pow]
  exact (pow_le_pow_iff_left₀ hleftpos hqpos (by norm_num : 10 ≠ 0)).mp hpowle

lemma threehalf_rpow_le : ((3/2 : ℝ) ^ pp) ≤ 9/4 := by
  have hbase : (1:ℝ) ≤ 3/2 := by norm_num
  have hle : pp ≤ 2 := by unfold pp; norm_num
  have h := Real.rpow_le_rpow_of_exponent_le hbase hle
  have hR : ((3/2 : ℝ) ^ (2:ℝ)) = 9/4 := by norm_num
  linarith

lemma wA_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : wA b ≤ wA a := by
  have hane : a ≠ 0 := by omega
  have hbne : b ≠ 0 := by omega
  simp only [wA, hane, hbne, if_false]
  have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hbR : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have hxy : 1 + 2*(a:ℝ)/3 ≤ 1 + 2*(b:ℝ)/3 := by nlinarith
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hxy (neg_nonpos.mpr (le_of_lt pp_pos))

lemma wC_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : wC b ≤ wC a := by
  have hane : a ≠ 0 := by omega
  have hbne : b ≠ 0 := by omega
  simp only [wC, hane, hbne, if_false]
  have hbR : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have hxy : 1 + (a:ℝ) ≤ 1 + (b:ℝ) := by linarith
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hxy (neg_nonpos.mpr (le_of_lt pp_pos))

lemma wA_1024_le : wA 1024 ≤ (1/240000 : ℝ) := by
  simp only [wA, show (1024:ℕ) ≠ 0 by norm_num, if_false]
  apply rpow_neg_pp_le (by positivity) (by norm_num)
  norm_num

lemma wC_1024_le : wC 1024 ≤ (1/500000 : ℝ) := by
  simp only [wC, show (1024:ℕ) ≠ 0 by norm_num, if_false]
  apply rpow_neg_pp_le (by positivity) (by norm_num)
  norm_num

lemma pp_gt_one : 1 < pp := by unfold pp; norm_num

lemma wA_nonneg (ℓ : ℕ) : 0 ≤ wA ℓ := by
  unfold wA; split_ifs <;> positivity
lemma wC_nonneg (ℓ : ℕ) : 0 ≤ wC ℓ := by
  unfold wC; split_ifs <;> positivity

lemma inv_two_thirds_rpow : ((2/3 : ℝ) ^ (-pp)) = (3/2 : ℝ) ^ pp := by
  have h2 : 0 ≤ (2/3 : ℝ) := by norm_num
  have hpos : 0 < (2/3 : ℝ) := by norm_num
  rw [Real.rpow_neg h2]
  have hinv : ((3/2 : ℝ)) = (2/3 : ℝ)⁻¹ := by norm_num
  rw [hinv, Real.inv_rpow (le_of_lt hpos)]

lemma wA_le_series (ℓ : ℕ) : wA ℓ ≤ (9/4) * (((ℓ : ℝ) ^ pp)⁻¹) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [wA, pp, Real.zero_rpow pp_pos.ne']
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ
    have hℓpos : (0:ℝ) < (ℓ:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hℓ
    simp only [wA, hℓ, if_false]
    have hxpos : (0:ℝ) < (2/3 : ℝ) * (ℓ:ℝ) := by positivity
    have hbase : (2/3 : ℝ) * (ℓ:ℝ) ≤ 1 + 2*(ℓ:ℝ)/3 := by ring_nf; norm_num
    have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
    have h1 : (1 + 2*(ℓ:ℝ)/3) ^ (-pp) ≤ ((2/3 : ℝ)*(ℓ:ℝ)) ^ (-pp) :=
      Real.rpow_le_rpow_of_nonpos hxpos hbase hneg
    have hmul : ((2/3 : ℝ)*(ℓ:ℝ)) ^ (-pp) = ((2/3:ℝ)^(-pp)) * ((ℓ:ℝ)^(-pp)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) (le_of_lt hℓpos)]
    have hpow : ((ℓ:ℝ)^(-pp)) = (((ℓ:ℝ)^pp)⁻¹) := Real.rpow_neg (le_of_lt hℓpos) pp
    calc
      (1 + 2*(ℓ:ℝ)/3) ^ (-pp)
          ≤ ((2/3 : ℝ)*(ℓ:ℝ)) ^ (-pp) := h1
      _ = ((2/3:ℝ)^(-pp)) * ((ℓ:ℝ)^(-pp)) := hmul
      _ = ((3/2:ℝ)^pp) * (((ℓ:ℝ)^pp)⁻¹) := by rw [inv_two_thirds_rpow, hpow]
      _ ≤ (9/4) * (((ℓ:ℝ)^pp)⁻¹) := by
            have hnonneg : 0 ≤ (((ℓ:ℝ)^pp)⁻¹) := by positivity
            gcongr
            exact threehalf_rpow_le
      _ = (9/4) * (((ℓ:ℝ)^pp)⁻¹) := rfl

lemma wC_le_series (ℓ : ℕ) : wC ℓ ≤ (((ℓ : ℝ) ^ pp)⁻¹) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [wC, pp, Real.zero_rpow pp_pos.ne']
  · have hℓpos : (0:ℝ) < (ℓ:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hℓ
    simp only [wC, hℓ, if_false]
    have hbase : (ℓ:ℝ) ≤ 1 + (ℓ:ℝ) := by linarith
    have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
    have h1 : (1 + (ℓ:ℝ)) ^ (-pp) ≤ ((ℓ:ℝ)) ^ (-pp) :=
      Real.rpow_le_rpow_of_nonpos hℓpos hbase hneg
    simpa [Real.rpow_neg (le_of_lt hℓpos) pp] using h1

lemma summable_wA : Summable wA := by
  have hps : Summable (fun ℓ : ℕ => ((ℓ : ℝ) ^ pp)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr pp_gt_one
  have hmajor : Summable (fun ℓ : ℕ => (9/4) * (((ℓ : ℝ) ^ pp)⁻¹)) :=
    hps.mul_left (9/4)
  exact Summable.of_nonneg_of_le (fun ℓ => wA_nonneg ℓ) (fun ℓ => wA_le_series ℓ) hmajor

lemma summable_wC : Summable wC := by
  have hps : Summable (fun ℓ : ℕ => ((ℓ : ℝ) ^ pp)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr pp_gt_one
  exact Summable.of_nonneg_of_le (fun ℓ => wC_nonneg ℓ) (fun ℓ => wC_le_series ℓ) hps

lemma two_pow_mul_rpow_neg (k : ℕ) :
    ((2:ℝ)^k) * (((2:ℝ)^k) ^ (-pp)) = ((2:ℝ)^(1 - pp))^k := by
  have h2pos : (0:ℝ) < 2 := by norm_num
  have hposk : (0:ℝ) < (2:ℝ)^k := by positivity
  calc
    ((2:ℝ)^k) * (((2:ℝ)^k) ^ (-pp))
        = ((2:ℝ)^(k:ℝ)) * (((2:ℝ)^(k:ℝ)) ^ (-pp)) := by
            rw [Real.rpow_natCast]
    _ = ((2:ℝ)^(k:ℝ)) * ((2:ℝ) ^ ((k:ℝ) * (-pp))) := by
            rw [Real.rpow_mul (le_of_lt h2pos)]
    _ = ((2:ℝ) ^ ((k:ℝ) + (k:ℝ) * (-pp))) := by
            rw [← Real.rpow_add h2pos]
    _ = ((2:ℝ) ^ ((1 - pp) * (k:ℝ))) := by ring_nf
    _ = ((2:ℝ)^(1 - pp)) ^ (k:ℝ) := by
            rw [Real.rpow_mul (le_of_lt h2pos)]
    _ = ((2:ℝ)^(1 - pp)) ^ k := by rw [Real.rpow_natCast]

noncomputable def qconst : ℝ := 27/50
lemma qconst_nonneg : 0 ≤ qconst := by unfold qconst; norm_num
lemma qconst_lt_one : qconst < 1 := by unfold qconst; norm_num

noncomputable def tailMajorA (k : ℕ) : ℝ :=
  if k < 10 then (2:ℝ)^k * (1/240000 : ℝ) else (9/4) * qconst^k

noncomputable def tailMajorC (k : ℕ) : ℝ :=
  if k < 10 then (2:ℝ)^k * (1/500000 : ℝ) else qconst^k

lemma tailMajorA_nonneg (k : ℕ) : 0 ≤ tailMajorA k := by
  unfold tailMajorA
  split_ifs with h
  · positivity
  · exact mul_nonneg (by norm_num) (pow_nonneg qconst_nonneg k)

lemma tailMajorC_nonneg (k : ℕ) : 0 ≤ tailMajorC k := by
  unfold tailMajorC
  split_ifs with h
  · positivity
  · exact pow_nonneg qconst_nonneg k

lemma wA_tail_term_le (k : ℕ) :
    (2:ℝ)^k * wA (2^k + 1024) ≤ tailMajorA k := by
  by_cases hk : k < 10
  · have hk' : ¬ (10 ≤ k) := by omega
    simp only [tailMajorA, hk, if_true]
    have h1024 : (1024:ℕ) ≤ 2^k + 1024 := Nat.le_add_left 1024 (2^k)
    have hanti : wA (2^k + 1024) ≤ wA 1024 := wA_antitone (by norm_num) h1024
    have h1024b : wA 1024 ≤ (1/240000 : ℝ) := wA_1024_le
    have hpowpos : (0:ℝ) ≤ (2:ℝ)^k := by positivity
    calc
      (2:ℝ)^k * wA (2^k + 1024) ≤ (2:ℝ)^k * wA 1024 := by gcongr
      _ ≤ (2:ℝ)^k * (1/240000 : ℝ) := by gcongr
  · have hk10 : 10 ≤ k := by omega
    simp only [tailMajorA, hk, if_false]
    have hpowpos : (0:ℝ) < (2:ℝ)^k := by positivity
    have hbasepos : (0:ℝ) < (2/3 : ℝ) * ((2:ℝ)^k) := by positivity
    have hbasele : (2/3 : ℝ) * ((2:ℝ)^k) ≤ 1 + 2*((2:ℝ)^k + 1024)/3 := by
      nlinarith
    have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
    have h1 : (1 + 2*((2:ℝ)^k + 1024)/3) ^ (-pp) ≤ (((2/3 : ℝ)*((2:ℝ)^k))) ^ (-pp) :=
      Real.rpow_le_rpow_of_nonpos hbasepos hbasele hneg
    have h2 : (((2/3 : ℝ)*((2:ℝ)^k))) ^ (-pp) =
        ((2/3 : ℝ)^(-pp)) * (((2:ℝ)^k) ^ (-pp)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2/3) (le_of_lt hpowpos)]
    have h32 : ((2/3 : ℝ)^(-pp)) = (3/2:ℝ)^pp := inv_two_thirds_rpow
    have hw : wA (2^k + 1024) = (1 + 2*((2:ℝ)^k + 1024)/3) ^ (-pp) := by
      simp [wA, show 2^k + 1024 ≠ 0 by positivity]
    calc
      (2:ℝ)^k * wA (2^k + 1024)
          = (2:ℝ)^k * (1 + 2*((2:ℝ)^k + 1024)/3) ^ (-pp) := by rw [hw]
      _ ≤ (2:ℝ)^k * (((2/3 : ℝ)*((2:ℝ)^k)) ^ (-pp)) := by gcongr
      _ = ((3/2:ℝ)^pp) * (((2:ℝ)^k) * (((2:ℝ)^k) ^ (-pp))) := by
            rw [h2, h32]; ring
      _ = ((3/2:ℝ)^pp) * ((2:ℝ)^(1 - pp))^k := by rw [two_pow_mul_rpow_neg]
      _ ≤ (9/4) * qconst^k := by
            have hqle : (2:ℝ)^(1-pp) ≤ qconst := by
              change (2:ℝ)^(1-pp) ≤ (27/50:ℝ)
              exact two_rpow_le_q
            have hqpow : ((2:ℝ)^(1 - pp))^k ≤ qconst^k :=
              pow_le_pow_left₀ (by positivity) hqle k
            gcongr
            exact threehalf_rpow_le

lemma wC_tail_term_le (k : ℕ) :
    (2:ℝ)^k * wC (2^k + 1024) ≤ tailMajorC k := by
  by_cases hk : k < 10
  · simp only [tailMajorC, hk, if_true]
    have h1024 : (1024:ℕ) ≤ 2^k + 1024 := Nat.le_add_left 1024 (2^k)
    have hanti : wC (2^k + 1024) ≤ wC 1024 := wC_antitone (by norm_num) h1024
    have h1024b : wC 1024 ≤ (1/500000 : ℝ) := wC_1024_le
    calc
      (2:ℝ)^k * wC (2^k + 1024) ≤ (2:ℝ)^k * wC 1024 := by gcongr
      _ ≤ (2:ℝ)^k * (1/500000 : ℝ) := by gcongr
  · simp only [tailMajorC, hk, if_false]
    have hpowpos : (0:ℝ) < (2:ℝ)^k := by positivity
    have hbase : ((2:ℝ)^k) ≤ 1 + ((2:ℝ)^k + 1024) := by linarith
    have hneg : -pp ≤ 0 := neg_nonpos.mpr (le_of_lt pp_pos)
    have h1 : (1 + ((2:ℝ)^k + 1024)) ^ (-pp) ≤ ((2:ℝ)^k) ^ (-pp) :=
      Real.rpow_le_rpow_of_nonpos hpowpos hbase hneg
    have hw : wC (2^k + 1024) = (1 + ((2:ℝ)^k + 1024)) ^ (-pp) := by
      simp [wC]
    calc
      (2:ℝ)^k * wC (2^k + 1024)
          = (2:ℝ)^k * (1 + ((2:ℝ)^k + 1024)) ^ (-pp) := by rw [hw]
      _ ≤ (2:ℝ)^k * (((2:ℝ)^k) ^ (-pp)) := by gcongr
      _ = ((2:ℝ)^(1 - pp))^k := two_pow_mul_rpow_neg k
      _ ≤ qconst^k := by
            have hqle : (2:ℝ)^(1-pp) ≤ qconst := by
              change (2:ℝ)^(1-pp) ≤ (27/50:ℝ)
              exact two_rpow_le_q
            exact pow_le_pow_left₀ (by positivity) hqle k

lemma tailMajorA_summable : Summable tailMajorA := by
  have hgeo0 : Summable (fun n : ℕ => qconst^n) :=
    summable_geometric_of_lt_one qconst_nonneg qconst_lt_one
  have hgeo : Summable (fun n : ℕ => (9/4) * qconst^(n+10)) := by
    have heq : (fun n : ℕ => (9/4) * qconst^(n+10)) =
        (fun n : ℕ => ((9/4) * qconst^10) * qconst^n) := by
      funext n; rw [pow_add]; ring
    rw [heq]; exact hgeo0.mul_left _
  have hshift : Summable (fun n : ℕ => tailMajorA (n+10)) := by
    have heq : (fun n : ℕ => tailMajorA (n+10)) =
        (fun n : ℕ => (9/4) * qconst^(n+10)) := by
      funext n
      simp only [tailMajorA, show ¬ (n + 10 < 10) by omega, if_false]
    rw [heq]; exact hgeo
  exact (summable_nat_add_iff 10).mp hshift

lemma tailMajorC_summable : Summable tailMajorC := by
  have hgeo0 : Summable (fun n : ℕ => qconst^n) :=
    summable_geometric_of_lt_one qconst_nonneg qconst_lt_one
  have hgeo : Summable (fun n : ℕ => qconst^(n+10)) := by
    have heq : (fun n : ℕ => qconst^(n+10)) =
        (fun n : ℕ => (qconst^10) * qconst^n) := by
      funext n; rw [pow_add]; ring
    rw [heq]; exact hgeo0.mul_left _
  have hshift : Summable (fun n : ℕ => tailMajorC (n+10)) := by
    have heq : (fun n : ℕ => tailMajorC (n+10)) =
        (fun n : ℕ => qconst^(n+10)) := by
      funext n
      simp only [tailMajorC, show ¬ (n + 10 < 10) by omega, if_false]
    rw [heq]; exact hgeo
  exact (summable_nat_add_iff 10).mp hshift

lemma tsum_tailMajorA_eq :
    (∑' k : ℕ, tailMajorA k) =
      (1023/240000 : ℝ) + (9/4) * qconst^10 * (1 - qconst)⁻¹ := by
  have hs := tailMajorA_summable.sum_add_tsum_nat_add 10
  rw [← hs]
  have hfin : (∑ i ∈ Finset.range 10, tailMajorA i) = (1023/240000 : ℝ) := by
    simp only [tailMajorA, show (0:ℕ)<10 by norm_num, show (1:ℕ)<10 by norm_num,
      show (2:ℕ)<10 by norm_num, show (3:ℕ)<10 by norm_num,
      show (4:ℕ)<10 by norm_num, show (5:ℕ)<10 by norm_num,
      show (6:ℕ)<10 by norm_num, show (7:ℕ)<10 by norm_num,
      show (8:ℕ)<10 by norm_num, show (9:ℕ)<10 by norm_num, if_true]
    norm_num [Finset.sum_range_succ]
  have htail : (∑' n : ℕ, tailMajorA (n+10)) =
      (9/4) * qconst^10 * (1 - qconst)⁻¹ := by
    have heq : (fun n : ℕ => tailMajorA (n+10)) =
        (fun n : ℕ => ((9/4) * qconst^10) * qconst^n) := by
      funext n
      simp only [tailMajorA, show ¬ (n + 10 < 10) by omega, if_false, pow_add]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one qconst_nonneg qconst_lt_one]
  rw [hfin, htail]

lemma tsum_tailMajorC_eq :
    (∑' k : ℕ, tailMajorC k) =
      (1023/500000 : ℝ) + qconst^10 * (1 - qconst)⁻¹ := by
  have hs := tailMajorC_summable.sum_add_tsum_nat_add 10
  rw [← hs]
  have hfin : (∑ i ∈ Finset.range 10, tailMajorC i) = (1023/500000 : ℝ) := by
    simp only [tailMajorC, show (0:ℕ)<10 by norm_num, show (1:ℕ)<10 by norm_num,
      show (2:ℕ)<10 by norm_num, show (3:ℕ)<10 by norm_num,
      show (4:ℕ)<10 by norm_num, show (5:ℕ)<10 by norm_num,
      show (6:ℕ)<10 by norm_num, show (7:ℕ)<10 by norm_num,
      show (8:ℕ)<10 by norm_num, show (9:ℕ)<10 by norm_num, if_true]
    norm_num [Finset.sum_range_succ]
  have htail : (∑' n : ℕ, tailMajorC (n+10)) =
      qconst^10 * (1 - qconst)⁻¹ := by
    have heq : (fun n : ℕ => tailMajorC (n+10)) =
        (fun n : ℕ => (qconst^10) * qconst^n) := by
      funext n
      simp only [tailMajorC, show ¬ (n + 10 < 10) by omega, if_false, pow_add]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one qconst_nonneg qconst_lt_one]
  rw [hfin, htail]

lemma tsum_tailMajorA_bound : (∑' k : ℕ, tailMajorA k) ≤ (3/200 : ℝ) := by
  rw [tsum_tailMajorA_eq]
  unfold qconst
  norm_num

lemma tsum_tailMajorC_bound : (∑' k : ℕ, tailMajorC k) ≤ (7/1000 : ℝ) := by
  rw [tsum_tailMajorC_eq]
  unfold qconst
  norm_num

lemma tsum_tail_wA_le : (∑' k : ℕ, wA (k + 1024)) ≤ (2/125 : ℝ) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ wA (k + 1024) := fun k => wA_nonneg _
  apply Real.tsum_le_of_sum_range_le hnonneg
  intro N
  let f : ℕ → ℝ := fun k => wA (k + 1024)
  have hfnonneg : ∀ k, 0 ≤ f k := fun k => wA_nonneg _
  have hfmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    exact wA_antitone (by omega) (by omega)
  have hNle : N ≤ 2^N := by
    cases N with
    | zero => simp
    | succ n => exact le_of_lt Nat.lt_two_pow_self
  have hsubset : (∑ k ∈ Finset.range N, f k) ≤ ∑ k ∈ Finset.range (2^N), f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      exact lt_of_lt_of_le hk hNle
    · intro i hi hni; exact hfnonneg i
  have hcond := Finset.le_sum_condensed (f := f) hfmono N
  have hcond' : (∑ k ∈ Finset.range (2^N), f k) ≤
      f 0 + ∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) := by
    simpa [nsmul_eq_mul] using hcond
  have hterm : ∀ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) ≤ tailMajorA k := by
    intro k hk
    exact wA_tail_term_le k
  have hsumterm : (∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k)) ≤
      ∑' k : ℕ, tailMajorA k := by
    calc
      (∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k))
          ≤ ∑ k ∈ Finset.range N, tailMajorA k := Finset.sum_le_sum hterm
      _ ≤ ∑' k : ℕ, tailMajorA k :=
            tailMajorA_summable.sum_le_tsum (Finset.range N)
              (fun i hi => tailMajorA_nonneg i)
  have hf0 : f 0 ≤ (1/240000 : ℝ) := by
    simpa [f] using wA_1024_le
  calc
    (∑ k ∈ Finset.range N, f k)
        ≤ ∑ k ∈ Finset.range (2^N), f k := hsubset
    _ ≤ f 0 + ∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) := hcond'
    _ ≤ f 0 + ∑' k : ℕ, tailMajorA k := add_le_add le_rfl hsumterm
    _ ≤ (1/240000 : ℝ) + (3/200 : ℝ) :=
          add_le_add hf0 tsum_tailMajorA_bound
    _ ≤ (2/125 : ℝ) := by norm_num

lemma tsum_tail_wC_le : (∑' k : ℕ, wC (k + 1024)) ≤ (1/125 : ℝ) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ wC (k + 1024) := fun k => wC_nonneg _
  apply Real.tsum_le_of_sum_range_le hnonneg
  intro N
  let f : ℕ → ℝ := fun k => wC (k + 1024)
  have hfnonneg : ∀ k, 0 ≤ f k := fun k => wC_nonneg _
  have hfmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    exact wC_antitone (by omega) (by omega)
  have hNle : N ≤ 2^N := by
    cases N with
    | zero => simp
    | succ n => exact le_of_lt Nat.lt_two_pow_self
  have hsubset : (∑ k ∈ Finset.range N, f k) ≤ ∑ k ∈ Finset.range (2^N), f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      exact lt_of_lt_of_le hk hNle
    · intro i hi hni; exact hfnonneg i
  have hcond := Finset.le_sum_condensed (f := f) hfmono N
  have hcond' : (∑ k ∈ Finset.range (2^N), f k) ≤
      f 0 + ∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) := by
    simpa [nsmul_eq_mul] using hcond
  have hterm : ∀ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) ≤ tailMajorC k := by
    intro k hk
    exact wC_tail_term_le k
  have hsumterm : (∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k)) ≤
      ∑' k : ℕ, tailMajorC k := by
    calc
      (∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k))
          ≤ ∑ k ∈ Finset.range N, tailMajorC k := Finset.sum_le_sum hterm
      _ ≤ ∑' k : ℕ, tailMajorC k :=
            tailMajorC_summable.sum_le_tsum (Finset.range N)
              (fun i hi => tailMajorC_nonneg i)
  have hf0 : f 0 ≤ (1/500000 : ℝ) := by
    simpa [f] using wC_1024_le
  calc
    (∑ k ∈ Finset.range N, f k)
        ≤ ∑ k ∈ Finset.range (2^N), f k := hsubset
    _ ≤ f 0 + ∑ k ∈ Finset.range N, (2:ℝ)^k * f (2^k) := hcond'
    _ ≤ f 0 + ∑' k : ℕ, tailMajorC k := add_le_add le_rfl hsumterm
    _ ≤ (1/500000 : ℝ) + (7/1000 : ℝ) :=
          add_le_add hf0 tsum_tailMajorC_bound
    _ ≤ (1/125 : ℝ) := by norm_num


def chunkSum (f : ℕ → ℝ) (start : ℕ) : List ℕ → ℝ
| [] => 0
| n :: ns => (∑ i ∈ Finset.range n, f (start + i)) + chunkSum f (start + n) ns

lemma chunkSum_eq (f : ℕ → ℝ) (start : ℕ) (lens : List ℕ) :
    chunkSum f start lens = ∑ i ∈ Finset.range lens.sum, f (start + i) := by
  induction lens generalizing start with
  | nil => simp [chunkSum]
  | cons n ns ih =>
      rw [chunkSum, ih (start + n), List.sum_cons, Finset.sum_range_add]
      ring_nf

lemma wA_le_of (ℓ : ℕ) (B : ℝ) (hℓ : ℓ ≠ 0) (hB : 0 ≤ B)
    (h : 1 ≤ B ^ 10 * (1 + 2*(ℓ:ℝ)/3) ^ 19) : wA ℓ ≤ B := by
  simp only [wA, hℓ, if_false]
  exact rpow_neg_pp_le (by positivity) hB h

lemma wC_le_of (ℓ : ℕ) (B : ℝ) (hℓ : ℓ ≠ 0) (hB : 0 ≤ B)
    (h : 1 ≤ B ^ 10 * (1 + (ℓ:ℝ)) ^ 19) : wC ℓ ≤ B := by
  simp only [wC, hℓ, if_false]
  exact rpow_neg_pp_le (by positivity) hB h


lemma head_bounds : (∑ l ∈ Finset.range 1024, wA l) ≤ (1.28 : ℝ) ∧ (∑ l ∈ Finset.range 1024, wC l) ≤ (0.756 : ℝ) := by
  have hbA0 : (∑ j ∈ Finset.range 1, wA (1 + j)) ≤ (1 : ℝ) * 0.37886754 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (1 + j) ≤ (0.37886754 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (1 : ℕ) ≤ 1 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 1) hle
      have hb : wA (1 : ℕ) ≤ (0.37886754 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (1 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.37886754 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.37886754 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC0 : (∑ j ∈ Finset.range 1, wC (1 + j)) ≤ (1 : ℝ) * 0.26794338 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (1 + j) ≤ (0.26794338 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (1 : ℕ) ≤ 1 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 1) hle
      have hb : wC (1 : ℕ) ≤ (0.26794338 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (1 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.26794338 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.26794338 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA1 : (∑ j ∈ Finset.range 1, wA (2 + j)) ≤ (1 : ℝ) * 0.19991443 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (2 + j) ≤ (0.19991443 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (2 : ℕ) ≤ 2 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 2) hle
      have hb : wA (2 : ℕ) ≤ (0.19991443 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (2 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.19991443 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.19991443 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC1 : (∑ j ∈ Finset.range 1, wC (2 + j)) ≤ (1 : ℝ) * 0.1240137 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (2 + j) ≤ (0.1240137 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (2 : ℕ) ≤ 2 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 2) hle
      have hb : wC (2 : ℕ) ≤ (0.1240137 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (2 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.1240137 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.1240137 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA2 : (∑ j ∈ Finset.range 1, wA (3 + j)) ≤ (1 : ℝ) * 0.1240137 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (3 + j) ≤ (0.1240137 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (3 : ℕ) ≤ 3 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 3) hle
      have hb : wA (3 : ℕ) ≤ (0.1240137 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (3 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.1240137 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.1240137 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC2 : (∑ j ∈ Finset.range 1, wC (3 + j)) ≤ (1 : ℝ) * 0.07179366 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (3 + j) ≤ (0.07179366 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (3 : ℕ) ≤ 3 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 3) hle
      have hb : wC (3 : ℕ) ≤ (0.07179366 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (3 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.07179366 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.07179366 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA3 : (∑ j ∈ Finset.range 1, wA (4 + j)) ≤ (1 : ℝ) * 0.08470019 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (4 + j) ≤ (0.08470019 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (4 : ℕ) ≤ 4 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 4) hle
      have hb : wA (4 : ℕ) ≤ (0.08470019 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (4 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.08470019 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.08470019 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC3 : (∑ j ∈ Finset.range 1, wC (4 + j)) ≤ (1 : ℝ) * 0.04698477 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (4 + j) ≤ (0.04698477 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (4 : ℕ) ≤ 4 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 4) hle
      have hb : wC (4 : ℕ) ≤ (0.04698477 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (4 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.04698477 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.04698477 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA4 : (∑ j ∈ Finset.range 1, wA (5 + j)) ≤ (1 : ℝ) * 0.06166491 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (5 + j) ≤ (0.06166491 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (5 : ℕ) ≤ 5 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 5) hle
      have hb : wA (5 : ℕ) ≤ (0.06166491 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (5 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.06166491 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.06166491 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC4 : (∑ j ∈ Finset.range 1, wC (5 + j)) ≤ (1 : ℝ) * 0.03322866 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (5 + j) ≤ (0.03322866 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (5 : ℕ) ≤ 5 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 5) hle
      have hb : wC (5 : ℕ) ≤ (0.03322866 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (5 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.03322866 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.03322866 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA5 : (∑ j ∈ Finset.range 1, wA (6 + j)) ≤ (1 : ℝ) * 0.04698477 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (6 + j) ≤ (0.04698477 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (6 : ℕ) ≤ 6 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 6) hle
      have hb : wA (6 : ℕ) ≤ (0.04698477 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (6 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.04698477 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.04698477 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC5 : (∑ j ∈ Finset.range 1, wC (6 + j)) ≤ (1 : ℝ) * 0.02479214 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (6 + j) ≤ (0.02479214 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (6 : ℕ) ≤ 6 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 6) hle
      have hb : wC (6 : ℕ) ≤ (0.02479214 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (6 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.02479214 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.02479214 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA6 : (∑ j ∈ Finset.range 1, wA (7 + j)) ≤ (1 : ℝ) * 0.03704057 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (7 + j) ≤ (0.03704057 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (7 : ℕ) ≤ 7 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 7) hle
      have hb : wA (7 : ℕ) ≤ (0.03704057 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (7 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.03704057 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.03704057 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC6 : (∑ j ∈ Finset.range 1, wC (7 + j)) ≤ (1 : ℝ) * 0.01923665 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (7 + j) ≤ (0.01923665 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (7 : ℕ) ≤ 7 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 7) hle
      have hb : wC (7 : ℕ) ≤ (0.01923665 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (7 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.01923665 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.01923665 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA7 : (∑ j ∈ Finset.range 1, wA (8 + j)) ≤ (1 : ℝ) * 0.02998463 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (8 + j) ≤ (0.02998463 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (8 : ℕ) ≤ 8 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 8) hle
      have hb : wA (8 : ℕ) ≤ (0.02998463 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (8 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.02998463 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.02998463 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC7 : (∑ j ∈ Finset.range 1, wC (8 + j)) ≤ (1 : ℝ) * 0.01537941 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (8 + j) ≤ (0.01537941 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (8 : ℕ) ≤ 8 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 8) hle
      have hb : wC (8 : ℕ) ≤ (0.01537941 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (8 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.01537941 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.01537941 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA8 : (∑ j ∈ Finset.range 1, wA (9 + j)) ≤ (1 : ℝ) * 0.02479214 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (9 + j) ≤ (0.02479214 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (9 : ℕ) ≤ 9 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 9) hle
      have hb : wA (9 : ℕ) ≤ (0.02479214 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (9 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.02479214 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.02479214 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC8 : (∑ j ∈ Finset.range 1, wC (9 + j)) ≤ (1 : ℝ) * 0.01258927 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (9 + j) ≤ (0.01258927 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (9 : ℕ) ≤ 9 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 9) hle
      have hb : wC (9 : ℕ) ≤ (0.01258927 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (9 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.01258927 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.01258927 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA9 : (∑ j ∈ Finset.range 1, wA (10 + j)) ≤ (1 : ℝ) * 0.02085681 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (10 + j) ≤ (0.02085681 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (10 : ℕ) ≤ 10 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 10) hle
      have hb : wA (10 : ℕ) ≤ (0.02085681 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (10 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.02085681 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.02085681 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC9 : (∑ j ∈ Finset.range 1, wC (10 + j)) ≤ (1 : ℝ) * 0.010504 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (10 + j) ≤ (0.010504 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (10 : ℕ) ≤ 10 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 10) hle
      have hb : wC (10 : ℕ) ≤ (0.010504 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (10 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.010504 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.010504 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA10 : (∑ j ∈ Finset.range 1, wA (11 + j)) ≤ (1 : ℝ) * 0.01780101 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (11 + j) ≤ (0.01780101 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (11 : ℕ) ≤ 11 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 11) hle
      have hb : wA (11 : ℕ) ≤ (0.01780101 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (11 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.01780101 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.01780101 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC10 : (∑ j ∈ Finset.range 1, wC (11 + j)) ≤ (1 : ℝ) * 0.00890341 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (11 + j) ≤ (0.00890341 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (11 : ℕ) ≤ 11 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 11) hle
      have hb : wC (11 : ℕ) ≤ (0.00890341 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (11 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.00890341 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.00890341 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA11 : (∑ j ∈ Finset.range 1, wA (12 + j)) ≤ (1 : ℝ) * 0.01537941 := by
    have hterm : ∀ j ∈ Finset.range 1, wA (12 + j) ≤ (0.01537941 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (12 : ℕ) ≤ 12 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 12) hle
      have hb : wA (12 : ℕ) ≤ (0.01537941 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wA (12 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.01537941 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.01537941 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC11 : (∑ j ∈ Finset.range 1, wC (12 + j)) ≤ (1 : ℝ) * 0.00764731 := by
    have hterm : ∀ j ∈ Finset.range 1, wC (12 + j) ≤ (0.00764731 : ℝ) := by
      intro j hj
      have hjlt : j < 1 := Finset.mem_range.mp hj
      have hle : (12 : ℕ) ≤ 12 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 12) hle
      have hb : wC (12 : ℕ) ≤ (0.00764731 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 1, wC (12 + j)) ≤ ∑ _j ∈ Finset.range 1, (0.00764731 : ℝ) := Finset.sum_le_sum hterm
      _ = (1 : ℝ) * 0.00764731 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA12 : (∑ j ∈ Finset.range 2, wA (13 + j)) ≤ (2 : ℝ) * 0.01342687 := by
    have hterm : ∀ j ∈ Finset.range 2, wA (13 + j) ≤ (0.01342687 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (13 : ℕ) ≤ 13 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 13) hle
      have hb : wA (13 : ℕ) ≤ (0.01342687 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wA (13 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.01342687 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.01342687 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC12 : (∑ j ∈ Finset.range 2, wC (13 + j)) ≤ (2 : ℝ) * 0.0066429 := by
    have hterm : ∀ j ∈ Finset.range 2, wC (13 + j) ≤ (0.0066429 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (13 : ℕ) ≤ 13 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 13) hle
      have hb : wC (13 : ℕ) ≤ (0.0066429 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wC (13 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.0066429 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.0066429 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA13 : (∑ j ∈ Finset.range 2, wA (15 + j)) ≤ (2 : ℝ) * 0.010504 := by
    have hterm : ∀ j ∈ Finset.range 2, wA (15 + j) ≤ (0.010504 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (15 : ℕ) ≤ 15 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 15) hle
      have hb : wA (15 : ℕ) ≤ (0.010504 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wA (15 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.010504 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.010504 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC13 : (∑ j ∈ Finset.range 2, wC (15 + j)) ≤ (2 : ℝ) * 0.00515434 := by
    have hterm : ∀ j ∈ Finset.range 2, wC (15 + j) ≤ (0.00515434 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (15 : ℕ) ≤ 15 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 15) hle
      have hb : wC (15 : ℕ) ≤ (0.00515434 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wC (15 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.00515434 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.00515434 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA14 : (∑ j ∈ Finset.range 2, wA (17 + j)) ≤ (2 : ℝ) * 0.00845177 := by
    have hterm : ∀ j ∈ Finset.range 2, wA (17 + j) ≤ (0.00845177 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (17 : ℕ) ≤ 17 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 17) hle
      have hb : wA (17 : ℕ) ≤ (0.00845177 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wA (17 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.00845177 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.00845177 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC14 : (∑ j ∈ Finset.range 2, wC (17 + j)) ≤ (2 : ℝ) * 0.00412082 := by
    have hterm : ∀ j ∈ Finset.range 2, wC (17 + j) ≤ (0.00412082 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (17 : ℕ) ≤ 17 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 17) hle
      have hb : wC (17 : ℕ) ≤ (0.00412082 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wC (17 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.00412082 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.00412082 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA15 : (∑ j ∈ Finset.range 2, wA (19 + j)) ≤ (2 : ℝ) * 0.00695412 := by
    have hterm : ∀ j ∈ Finset.range 2, wA (19 + j) ≤ (0.00695412 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (19 : ℕ) ≤ 19 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 19) hle
      have hb : wA (19 : ℕ) ≤ (0.00695412 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wA (19 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.00695412 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.00695412 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC15 : (∑ j ∈ Finset.range 2, wC (19 + j)) ≤ (2 : ℝ) * 0.00337322 := by
    have hterm : ∀ j ∈ Finset.range 2, wC (19 + j) ≤ (0.00337322 : ℝ) := by
      intro j hj
      have hjlt : j < 2 := Finset.mem_range.mp hj
      have hle : (19 : ℕ) ≤ 19 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 19) hle
      have hb : wC (19 : ℕ) ≤ (0.00337322 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 2, wC (19 + j)) ≤ ∑ _j ∈ Finset.range 2, (0.00337322 : ℝ) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) * 0.00337322 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA16 : (∑ j ∈ Finset.range 3, wA (21 + j)) ≤ (3 : ℝ) * 0.00582677 := by
    have hterm : ∀ j ∈ Finset.range 3, wA (21 + j) ≤ (0.00582677 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (21 : ℕ) ≤ 21 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 21) hle
      have hb : wA (21 : ℕ) ≤ (0.00582677 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wA (21 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00582677 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00582677 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC16 : (∑ j ∈ Finset.range 3, wC (21 + j)) ≤ (3 : ℝ) * 0.00281449 := by
    have hterm : ∀ j ∈ Finset.range 3, wC (21 + j) ≤ (0.00281449 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (21 : ℕ) ≤ 21 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 21) hle
      have hb : wC (21 : ℕ) ≤ (0.00281449 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wC (21 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00281449 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00281449 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA17 : (∑ j ∈ Finset.range 3, wA (24 + j)) ≤ (3 : ℝ) * 0.00459355 := by
    have hterm : ∀ j ∈ Finset.range 3, wA (24 + j) ≤ (0.00459355 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (24 : ℕ) ≤ 24 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 24) hle
      have hb : wA (24 : ℕ) ≤ (0.00459355 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wA (24 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00459355 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00459355 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC17 : (∑ j ∈ Finset.range 3, wC (24 + j)) ≤ (3 : ℝ) * 0.00220758 := by
    have hterm : ∀ j ∈ Finset.range 3, wC (24 + j) ≤ (0.00220758 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (24 : ℕ) ≤ 24 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 24) hle
      have hb : wC (24 : ℕ) ≤ (0.00220758 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wC (24 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00220758 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00220758 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA18 : (∑ j ∈ Finset.range 3, wA (27 + j)) ≤ (3 : ℝ) * 0.00371852 := by
    have hterm : ∀ j ∈ Finset.range 3, wA (27 + j) ≤ (0.00371852 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (27 : ℕ) ≤ 27 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 27) hle
      have hb : wA (27 : ℕ) ≤ (0.00371852 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wA (27 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00371852 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00371852 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC18 : (∑ j ∈ Finset.range 3, wC (27 + j)) ≤ (3 : ℝ) * 0.00177993 := by
    have hterm : ∀ j ∈ Finset.range 3, wC (27 + j) ≤ (0.00177993 : ℝ) := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      have hle : (27 : ℕ) ≤ 27 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 27) hle
      have hb : wC (27 : ℕ) ≤ (0.00177993 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 3, wC (27 + j)) ≤ ∑ _j ∈ Finset.range 3, (0.00177993 : ℝ) := Finset.sum_le_sum hterm
      _ = (3 : ℝ) * 0.00177993 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA19 : (∑ j ∈ Finset.range 4, wA (30 + j)) ≤ (4 : ℝ) * 0.00307458 := by
    have hterm : ∀ j ∈ Finset.range 4, wA (30 + j) ≤ (0.00307458 : ℝ) := by
      intro j hj
      have hjlt : j < 4 := Finset.mem_range.mp hj
      have hle : (30 : ℕ) ≤ 30 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 30) hle
      have hb : wA (30 : ℕ) ≤ (0.00307458 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 4, wA (30 + j)) ≤ ∑ _j ∈ Finset.range 4, (0.00307458 : ℝ) := Finset.sum_le_sum hterm
      _ = (4 : ℝ) * 0.00307458 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC19 : (∑ j ∈ Finset.range 4, wC (30 + j)) ≤ (4 : ℝ) * 0.00146696 := by
    have hterm : ∀ j ∈ Finset.range 4, wC (30 + j) ≤ (0.00146696 : ℝ) := by
      intro j hj
      have hjlt : j < 4 := Finset.mem_range.mp hj
      have hle : (30 : ℕ) ≤ 30 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 30) hle
      have hb : wC (30 : ℕ) ≤ (0.00146696 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 4, wC (30 + j)) ≤ ∑ _j ∈ Finset.range 4, (0.00146696 : ℝ) := Finset.sum_le_sum hterm
      _ = (4 : ℝ) * 0.00146696 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA20 : (∑ j ∈ Finset.range 4, wA (34 + j)) ≤ (4 : ℝ) * 0.00244987 := by
    have hterm : ∀ j ∈ Finset.range 4, wA (34 + j) ≤ (0.00244987 : ℝ) := by
      intro j hj
      have hjlt : j < 4 := Finset.mem_range.mp hj
      have hle : (34 : ℕ) ≤ 34 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 34) hle
      have hb : wA (34 : ℕ) ≤ (0.00244987 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 4, wA (34 + j)) ≤ ∑ _j ∈ Finset.range 4, (0.00244987 : ℝ) := Finset.sum_le_sum hterm
      _ = (4 : ℝ) * 0.00244987 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC20 : (∑ j ∈ Finset.range 4, wC (34 + j)) ≤ (4 : ℝ) * 0.00116487 := by
    have hterm : ∀ j ∈ Finset.range 4, wC (34 + j) ≤ (0.00116487 : ℝ) := by
      intro j hj
      have hjlt : j < 4 := Finset.mem_range.mp hj
      have hle : (34 : ℕ) ≤ 34 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 34) hle
      have hb : wC (34 : ℕ) ≤ (0.00116487 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 4, wC (34 + j)) ≤ ∑ _j ∈ Finset.range 4, (0.00116487 : ℝ) := Finset.sum_le_sum hterm
      _ = (4 : ℝ) * 0.00116487 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA21 : (∑ j ∈ Finset.range 5, wA (38 + j)) ≤ (5 : ℝ) * 0.00200006 := by
    have hterm : ∀ j ∈ Finset.range 5, wA (38 + j) ≤ (0.00200006 : ℝ) := by
      intro j hj
      have hjlt : j < 5 := Finset.mem_range.mp hj
      have hle : (38 : ℕ) ≤ 38 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 38) hle
      have hb : wA (38 : ℕ) ≤ (0.00200006 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 5, wA (38 + j)) ≤ ∑ _j ∈ Finset.range 5, (0.00200006 : ℝ) := Finset.sum_le_sum hterm
      _ = (5 : ℝ) * 0.00200006 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC21 : (∑ j ∈ Finset.range 5, wC (38 + j)) ≤ (5 : ℝ) * 0.00094838 := by
    have hterm : ∀ j ∈ Finset.range 5, wC (38 + j) ≤ (0.00094838 : ℝ) := by
      intro j hj
      have hjlt : j < 5 := Finset.mem_range.mp hj
      have hle : (38 : ℕ) ≤ 38 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 38) hle
      have hb : wC (38 : ℕ) ≤ (0.00094838 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 5, wC (38 + j)) ≤ ∑ _j ∈ Finset.range 5, (0.00094838 : ℝ) := Finset.sum_le_sum hterm
      _ = (5 : ℝ) * 0.00094838 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA22 : (∑ j ∈ Finset.range 5, wA (43 + j)) ≤ (5 : ℝ) * 0.00159475 := by
    have hterm : ∀ j ∈ Finset.range 5, wA (43 + j) ≤ (0.00159475 : ℝ) := by
      intro j hj
      have hjlt : j < 5 := Finset.mem_range.mp hj
      have hle : (43 : ℕ) ≤ 43 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 43) hle
      have hb : wA (43 : ℕ) ≤ (0.00159475 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 5, wA (43 + j)) ≤ ∑ _j ∈ Finset.range 5, (0.00159475 : ℝ) := Finset.sum_le_sum hterm
      _ = (5 : ℝ) * 0.00159475 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC22 : (∑ j ∈ Finset.range 5, wC (43 + j)) ≤ (5 : ℝ) * 0.00075413 := by
    have hterm : ∀ j ∈ Finset.range 5, wC (43 + j) ≤ (0.00075413 : ℝ) := by
      intro j hj
      have hjlt : j < 5 := Finset.mem_range.mp hj
      have hle : (43 : ℕ) ≤ 43 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 43) hle
      have hb : wC (43 : ℕ) ≤ (0.00075413 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 5, wC (43 + j)) ≤ ∑ _j ∈ Finset.range 5, (0.00075413 : ℝ) := Finset.sum_le_sum hterm
      _ = (5 : ℝ) * 0.00075413 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA23 : (∑ j ∈ Finset.range 6, wA (48 + j)) ≤ (6 : ℝ) * 0.00130265 := by
    have hterm : ∀ j ∈ Finset.range 6, wA (48 + j) ≤ (0.00130265 : ℝ) := by
      intro j hj
      have hjlt : j < 6 := Finset.mem_range.mp hj
      have hle : (48 : ℕ) ≤ 48 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 48) hle
      have hb : wA (48 : ℕ) ≤ (0.00130265 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 6, wA (48 + j)) ≤ ∑ _j ∈ Finset.range 6, (0.00130265 : ℝ) := Finset.sum_le_sum hterm
      _ = (6 : ℝ) * 0.00130265 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC23 : (∑ j ∈ Finset.range 6, wC (48 + j)) ≤ (6 : ℝ) * 0.00061466 := by
    have hterm : ∀ j ∈ Finset.range 6, wC (48 + j) ≤ (0.00061466 : ℝ) := by
      intro j hj
      have hjlt : j < 6 := Finset.mem_range.mp hj
      have hle : (48 : ℕ) ≤ 48 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 48) hle
      have hb : wC (48 : ℕ) ≤ (0.00061466 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 6, wC (48 + j)) ≤ ∑ _j ∈ Finset.range 6, (0.00061466 : ℝ) := Finset.sum_le_sum hterm
      _ = (6 : ℝ) * 0.00061466 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA24 : (∑ j ∈ Finset.range 6, wA (54 + j)) ≤ (6 : ℝ) * 0.00104815 := by
    have hterm : ∀ j ∈ Finset.range 6, wA (54 + j) ≤ (0.00104815 : ℝ) := by
      intro j hj
      have hjlt : j < 6 := Finset.mem_range.mp hj
      have hle : (54 : ℕ) ≤ 54 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 54) hle
      have hb : wA (54 : ℕ) ≤ (0.00104815 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 6, wA (54 + j)) ≤ ∑ _j ∈ Finset.range 6, (0.00104815 : ℝ) := Finset.sum_le_sum hterm
      _ = (6 : ℝ) * 0.00104815 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC24 : (∑ j ∈ Finset.range 6, wC (54 + j)) ≤ (6 : ℝ) * 0.00049354 := by
    have hterm : ∀ j ∈ Finset.range 6, wC (54 + j) ≤ (0.00049354 : ℝ) := by
      intro j hj
      have hjlt : j < 6 := Finset.mem_range.mp hj
      have hle : (54 : ℕ) ≤ 54 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 54) hle
      have hb : wC (54 : ℕ) ≤ (0.00049354 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 6, wC (54 + j)) ≤ ∑ _j ∈ Finset.range 6, (0.00049354 : ℝ) := Finset.sum_le_sum hterm
      _ = (6 : ℝ) * 0.00049354 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA25 : (∑ j ∈ Finset.range 7, wA (60 + j)) ≤ (7 : ℝ) * 0.00086242 := by
    have hterm : ∀ j ∈ Finset.range 7, wA (60 + j) ≤ (0.00086242 : ℝ) := by
      intro j hj
      have hjlt : j < 7 := Finset.mem_range.mp hj
      have hle : (60 : ℕ) ≤ 60 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 60) hle
      have hb : wA (60 : ℕ) ≤ (0.00086242 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 7, wA (60 + j)) ≤ ∑ _j ∈ Finset.range 7, (0.00086242 : ℝ) := Finset.sum_le_sum hterm
      _ = (7 : ℝ) * 0.00086242 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC25 : (∑ j ∈ Finset.range 7, wC (60 + j)) ≤ (7 : ℝ) * 0.00040541 := by
    have hterm : ∀ j ∈ Finset.range 7, wC (60 + j) ≤ (0.00040541 : ℝ) := by
      intro j hj
      have hjlt : j < 7 := Finset.mem_range.mp hj
      have hle : (60 : ℕ) ≤ 60 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 60) hle
      have hb : wC (60 : ℕ) ≤ (0.00040541 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 7, wC (60 + j)) ≤ ∑ _j ∈ Finset.range 7, (0.00040541 : ℝ) := Finset.sum_le_sum hterm
      _ = (7 : ℝ) * 0.00040541 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA26 : (∑ j ∈ Finset.range 8, wA (67 + j)) ≤ (8 : ℝ) * 0.0007027 := by
    have hterm : ∀ j ∈ Finset.range 8, wA (67 + j) ≤ (0.0007027 : ℝ) := by
      intro j hj
      have hjlt : j < 8 := Finset.mem_range.mp hj
      have hle : (67 : ℕ) ≤ 67 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 67) hle
      have hb : wA (67 : ℕ) ≤ (0.0007027 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 8, wA (67 + j)) ≤ ∑ _j ∈ Finset.range 8, (0.0007027 : ℝ) := Finset.sum_le_sum hterm
      _ = (8 : ℝ) * 0.0007027 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC26 : (∑ j ∈ Finset.range 8, wC (67 + j)) ≤ (8 : ℝ) * 0.0003298 := by
    have hterm : ∀ j ∈ Finset.range 8, wC (67 + j) ≤ (0.0003298 : ℝ) := by
      intro j hj
      have hjlt : j < 8 := Finset.mem_range.mp hj
      have hle : (67 : ℕ) ≤ 67 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 67) hle
      have hb : wC (67 : ℕ) ≤ (0.0003298 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 8, wC (67 + j)) ≤ ∑ _j ∈ Finset.range 8, (0.0003298 : ℝ) := Finset.sum_le_sum hterm
      _ = (8 : ℝ) * 0.0003298 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA27 : (∑ j ∈ Finset.range 9, wA (75 + j)) ≤ (9 : ℝ) * 0.00056968 := by
    have hterm : ∀ j ∈ Finset.range 9, wA (75 + j) ≤ (0.00056968 : ℝ) := by
      intro j hj
      have hjlt : j < 9 := Finset.mem_range.mp hj
      have hle : (75 : ℕ) ≤ 75 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 75) hle
      have hb : wA (75 : ℕ) ≤ (0.00056968 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 9, wA (75 + j)) ≤ ∑ _j ∈ Finset.range 9, (0.00056968 : ℝ) := Finset.sum_le_sum hterm
      _ = (9 : ℝ) * 0.00056968 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC27 : (∑ j ∈ Finset.range 9, wC (75 + j)) ≤ (9 : ℝ) * 0.00026698 := by
    have hterm : ∀ j ∈ Finset.range 9, wC (75 + j) ≤ (0.00026698 : ℝ) := by
      intro j hj
      have hjlt : j < 9 := Finset.mem_range.mp hj
      have hle : (75 : ℕ) ≤ 75 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 75) hle
      have hb : wC (75 : ℕ) ≤ (0.00026698 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 9, wC (75 + j)) ≤ ∑ _j ∈ Finset.range 9, (0.00026698 : ℝ) := Finset.sum_le_sum hterm
      _ = (9 : ℝ) * 0.00026698 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA28 : (∑ j ∈ Finset.range 10, wA (84 + j)) ≤ (10 : ℝ) * 0.00046116 := by
    have hterm : ∀ j ∈ Finset.range 10, wA (84 + j) ≤ (0.00046116 : ℝ) := by
      intro j hj
      have hjlt : j < 10 := Finset.mem_range.mp hj
      have hle : (84 : ℕ) ≤ 84 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 84) hle
      have hb : wA (84 : ℕ) ≤ (0.00046116 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 10, wA (84 + j)) ≤ ∑ _j ∈ Finset.range 10, (0.00046116 : ℝ) := Finset.sum_le_sum hterm
      _ = (10 : ℝ) * 0.00046116 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC28 : (∑ j ∈ Finset.range 10, wC (84 + j)) ≤ (10 : ℝ) * 0.00021584 := by
    have hterm : ∀ j ∈ Finset.range 10, wC (84 + j) ≤ (0.00021584 : ℝ) := by
      intro j hj
      have hjlt : j < 10 := Finset.mem_range.mp hj
      have hle : (84 : ℕ) ≤ 84 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 84) hle
      have hb : wC (84 : ℕ) ≤ (0.00021584 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 10, wC (84 + j)) ≤ ∑ _j ∈ Finset.range 10, (0.00021584 : ℝ) := Finset.sum_le_sum hterm
      _ = (10 : ℝ) * 0.00021584 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA29 : (∑ j ∈ Finset.range 11, wA (94 + j)) ≤ (11 : ℝ) * 0.00037375 := by
    have hterm : ∀ j ∈ Finset.range 11, wA (94 + j) ≤ (0.00037375 : ℝ) := by
      intro j hj
      have hjlt : j < 11 := Finset.mem_range.mp hj
      have hle : (94 : ℕ) ≤ 94 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 94) hle
      have hb : wA (94 : ℕ) ≤ (0.00037375 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 11, wA (94 + j)) ≤ ∑ _j ∈ Finset.range 11, (0.00037375 : ℝ) := Finset.sum_le_sum hterm
      _ = (11 : ℝ) * 0.00037375 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC29 : (∑ j ∈ Finset.range 11, wC (94 + j)) ≤ (11 : ℝ) * 0.00017473 := by
    have hterm : ∀ j ∈ Finset.range 11, wC (94 + j) ≤ (0.00017473 : ℝ) := by
      intro j hj
      have hjlt : j < 11 := Finset.mem_range.mp hj
      have hle : (94 : ℕ) ≤ 94 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 94) hle
      have hb : wC (94 : ℕ) ≤ (0.00017473 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 11, wC (94 + j)) ≤ ∑ _j ∈ Finset.range 11, (0.00017473 : ℝ) := Finset.sum_le_sum hterm
      _ = (11 : ℝ) * 0.00017473 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA30 : (∑ j ∈ Finset.range 13, wA (105 + j)) ≤ (13 : ℝ) * 0.00030383 := by
    have hterm : ∀ j ∈ Finset.range 13, wA (105 + j) ≤ (0.00030383 : ℝ) := by
      intro j hj
      have hjlt : j < 13 := Finset.mem_range.mp hj
      have hle : (105 : ℕ) ≤ 105 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 105) hle
      have hb : wA (105 : ℕ) ≤ (0.00030383 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 13, wA (105 + j)) ≤ ∑ _j ∈ Finset.range 13, (0.00030383 : ℝ) := Finset.sum_le_sum hterm
      _ = (13 : ℝ) * 0.00030383 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC30 : (∑ j ∈ Finset.range 13, wC (105 + j)) ≤ (13 : ℝ) * 0.00014189 := by
    have hterm : ∀ j ∈ Finset.range 13, wC (105 + j) ≤ (0.00014189 : ℝ) := by
      intro j hj
      have hjlt : j < 13 := Finset.mem_range.mp hj
      have hle : (105 : ℕ) ≤ 105 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 105) hle
      have hb : wC (105 : ℕ) ≤ (0.00014189 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 13, wC (105 + j)) ≤ ∑ _j ∈ Finset.range 13, (0.00014189 : ℝ) := Finset.sum_le_sum hterm
      _ = (13 : ℝ) * 0.00014189 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA31 : (∑ j ∈ Finset.range 14, wA (118 + j)) ≤ (14 : ℝ) * 0.00024412 := by
    have hterm : ∀ j ∈ Finset.range 14, wA (118 + j) ≤ (0.00024412 : ℝ) := by
      intro j hj
      have hjlt : j < 14 := Finset.mem_range.mp hj
      have hle : (118 : ℕ) ≤ 118 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 118) hle
      have hb : wA (118 : ℕ) ≤ (0.00024412 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 14, wA (118 + j)) ≤ ∑ _j ∈ Finset.range 14, (0.00024412 : ℝ) := Finset.sum_le_sum hterm
      _ = (14 : ℝ) * 0.00024412 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC31 : (∑ j ∈ Finset.range 14, wC (118 + j)) ≤ (14 : ℝ) * 0.0001139 := by
    have hterm : ∀ j ∈ Finset.range 14, wC (118 + j) ≤ (0.0001139 : ℝ) := by
      intro j hj
      have hjlt : j < 14 := Finset.mem_range.mp hj
      have hle : (118 : ℕ) ≤ 118 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 118) hle
      have hb : wC (118 : ℕ) ≤ (0.0001139 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 14, wC (118 + j)) ≤ ∑ _j ∈ Finset.range 14, (0.0001139 : ℝ) := Finset.sum_le_sum hterm
      _ = (14 : ℝ) * 0.0001139 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA32 : (∑ j ∈ Finset.range 16, wA (132 + j)) ≤ (16 : ℝ) * 0.00019778 := by
    have hterm : ∀ j ∈ Finset.range 16, wA (132 + j) ≤ (0.00019778 : ℝ) := by
      intro j hj
      have hjlt : j < 16 := Finset.mem_range.mp hj
      have hle : (132 : ℕ) ≤ 132 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 132) hle
      have hb : wA (132 : ℕ) ≤ (0.00019778 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 16, wA (132 + j)) ≤ ∑ _j ∈ Finset.range 16, (0.00019778 : ℝ) := Finset.sum_le_sum hterm
      _ = (16 : ℝ) * 0.00019778 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC32 : (∑ j ∈ Finset.range 16, wC (132 + j)) ≤ (16 : ℝ) * 0.0000922 := by
    have hterm : ∀ j ∈ Finset.range 16, wC (132 + j) ≤ (0.0000922 : ℝ) := by
      intro j hj
      have hjlt : j < 16 := Finset.mem_range.mp hj
      have hle : (132 : ℕ) ≤ 132 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 132) hle
      have hb : wC (132 : ℕ) ≤ (0.0000922 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 16, wC (132 + j)) ≤ ∑ _j ∈ Finset.range 16, (0.0000922 : ℝ) := Finset.sum_le_sum hterm
      _ = (16 : ℝ) * 0.0000922 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA33 : (∑ j ∈ Finset.range 18, wA (148 + j)) ≤ (18 : ℝ) * 0.00015951 := by
    have hterm : ∀ j ∈ Finset.range 18, wA (148 + j) ≤ (0.00015951 : ℝ) := by
      intro j hj
      have hjlt : j < 18 := Finset.mem_range.mp hj
      have hle : (148 : ℕ) ≤ 148 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 148) hle
      have hb : wA (148 : ℕ) ≤ (0.00015951 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 18, wA (148 + j)) ≤ ∑ _j ∈ Finset.range 18, (0.00015951 : ℝ) := Finset.sum_le_sum hterm
      _ = (18 : ℝ) * 0.00015951 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC33 : (∑ j ∈ Finset.range 18, wC (148 + j)) ≤ (18 : ℝ) * 0.00007431 := by
    have hterm : ∀ j ∈ Finset.range 18, wC (148 + j) ≤ (0.00007431 : ℝ) := by
      intro j hj
      have hjlt : j < 18 := Finset.mem_range.mp hj
      have hle : (148 : ℕ) ≤ 148 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 148) hle
      have hb : wC (148 : ℕ) ≤ (0.00007431 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 18, wC (148 + j)) ≤ ∑ _j ∈ Finset.range 18, (0.00007431 : ℝ) := Finset.sum_le_sum hterm
      _ = (18 : ℝ) * 0.00007431 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA34 : (∑ j ∈ Finset.range 20, wA (166 + j)) ≤ (20 : ℝ) * 0.00012853 := by
    have hterm : ∀ j ∈ Finset.range 20, wA (166 + j) ≤ (0.00012853 : ℝ) := by
      intro j hj
      have hjlt : j < 20 := Finset.mem_range.mp hj
      have hle : (166 : ℕ) ≤ 166 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 166) hle
      have hb : wA (166 : ℕ) ≤ (0.00012853 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 20, wA (166 + j)) ≤ ∑ _j ∈ Finset.range 20, (0.00012853 : ℝ) := Finset.sum_le_sum hterm
      _ = (20 : ℝ) * 0.00012853 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC34 : (∑ j ∈ Finset.range 20, wC (166 + j)) ≤ (20 : ℝ) * 0.00005983 := by
    have hterm : ∀ j ∈ Finset.range 20, wC (166 + j) ≤ (0.00005983 : ℝ) := by
      intro j hj
      have hjlt : j < 20 := Finset.mem_range.mp hj
      have hle : (166 : ℕ) ≤ 166 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 166) hle
      have hb : wC (166 : ℕ) ≤ (0.00005983 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 20, wC (166 + j)) ≤ ∑ _j ∈ Finset.range 20, (0.00005983 : ℝ) := Finset.sum_le_sum hterm
      _ = (20 : ℝ) * 0.00005983 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA35 : (∑ j ∈ Finset.range 22, wA (186 + j)) ≤ (22 : ℝ) * 0.00010374 := by
    have hterm : ∀ j ∈ Finset.range 22, wA (186 + j) ≤ (0.00010374 : ℝ) := by
      intro j hj
      have hjlt : j < 22 := Finset.mem_range.mp hj
      have hle : (186 : ℕ) ≤ 186 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 186) hle
      have hb : wA (186 : ℕ) ≤ (0.00010374 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 22, wA (186 + j)) ≤ ∑ _j ∈ Finset.range 22, (0.00010374 : ℝ) := Finset.sum_le_sum hterm
      _ = (22 : ℝ) * 0.00010374 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC35 : (∑ j ∈ Finset.range 22, wC (186 + j)) ≤ (22 : ℝ) * 0.00004827 := by
    have hterm : ∀ j ∈ Finset.range 22, wC (186 + j) ≤ (0.00004827 : ℝ) := by
      intro j hj
      have hjlt : j < 22 := Finset.mem_range.mp hj
      have hle : (186 : ℕ) ≤ 186 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 186) hle
      have hb : wC (186 : ℕ) ≤ (0.00004827 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 22, wC (186 + j)) ≤ ∑ _j ∈ Finset.range 22, (0.00004827 : ℝ) := Finset.sum_le_sum hterm
      _ = (22 : ℝ) * 0.00004827 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA36 : (∑ j ∈ Finset.range 25, wA (208 + j)) ≤ (25 : ℝ) * 0.00008402 := by
    have hterm : ∀ j ∈ Finset.range 25, wA (208 + j) ≤ (0.00008402 : ℝ) := by
      intro j hj
      have hjlt : j < 25 := Finset.mem_range.mp hj
      have hle : (208 : ℕ) ≤ 208 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 208) hle
      have hb : wA (208 : ℕ) ≤ (0.00008402 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 25, wA (208 + j)) ≤ ∑ _j ∈ Finset.range 25, (0.00008402 : ℝ) := Finset.sum_le_sum hterm
      _ = (25 : ℝ) * 0.00008402 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC36 : (∑ j ∈ Finset.range 25, wC (208 + j)) ≤ (25 : ℝ) * 0.00003907 := by
    have hterm : ∀ j ∈ Finset.range 25, wC (208 + j) ≤ (0.00003907 : ℝ) := by
      intro j hj
      have hjlt : j < 25 := Finset.mem_range.mp hj
      have hle : (208 : ℕ) ≤ 208 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 208) hle
      have hb : wC (208 : ℕ) ≤ (0.00003907 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 25, wC (208 + j)) ≤ ∑ _j ∈ Finset.range 25, (0.00003907 : ℝ) := Finset.sum_le_sum hterm
      _ = (25 : ℝ) * 0.00003907 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA37 : (∑ j ∈ Finset.range 28, wA (233 + j)) ≤ (28 : ℝ) * 0.00006783 := by
    have hterm : ∀ j ∈ Finset.range 28, wA (233 + j) ≤ (0.00006783 : ℝ) := by
      intro j hj
      have hjlt : j < 28 := Finset.mem_range.mp hj
      have hle : (233 : ℕ) ≤ 233 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 233) hle
      have hb : wA (233 : ℕ) ≤ (0.00006783 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 28, wA (233 + j)) ≤ ∑ _j ∈ Finset.range 28, (0.00006783 : ℝ) := Finset.sum_le_sum hterm
      _ = (28 : ℝ) * 0.00006783 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC37 : (∑ j ∈ Finset.range 28, wC (233 + j)) ≤ (28 : ℝ) * 0.00003153 := by
    have hterm : ∀ j ∈ Finset.range 28, wC (233 + j) ≤ (0.00003153 : ℝ) := by
      intro j hj
      have hjlt : j < 28 := Finset.mem_range.mp hj
      have hle : (233 : ℕ) ≤ 233 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 233) hle
      have hb : wC (233 : ℕ) ≤ (0.00003153 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 28, wC (233 + j)) ≤ ∑ _j ∈ Finset.range 28, (0.00003153 : ℝ) := Finset.sum_le_sum hterm
      _ = (28 : ℝ) * 0.00003153 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA38 : (∑ j ∈ Finset.range 31, wA (261 + j)) ≤ (31 : ℝ) * 0.00005475 := by
    have hterm : ∀ j ∈ Finset.range 31, wA (261 + j) ≤ (0.00005475 : ℝ) := by
      intro j hj
      have hjlt : j < 31 := Finset.mem_range.mp hj
      have hle : (261 : ℕ) ≤ 261 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 261) hle
      have hb : wA (261 : ℕ) ≤ (0.00005475 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 31, wA (261 + j)) ≤ ∑ _j ∈ Finset.range 31, (0.00005475 : ℝ) := Finset.sum_le_sum hterm
      _ = (31 : ℝ) * 0.00005475 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC38 : (∑ j ∈ Finset.range 31, wC (261 + j)) ≤ (31 : ℝ) * 0.00002544 := by
    have hterm : ∀ j ∈ Finset.range 31, wC (261 + j) ≤ (0.00002544 : ℝ) := by
      intro j hj
      have hjlt : j < 31 := Finset.mem_range.mp hj
      have hle : (261 : ℕ) ≤ 261 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 261) hle
      have hb : wC (261 : ℕ) ≤ (0.00002544 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 31, wC (261 + j)) ≤ ∑ _j ∈ Finset.range 31, (0.00002544 : ℝ) := Finset.sum_le_sum hterm
      _ = (31 : ℝ) * 0.00002544 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA39 : (∑ j ∈ Finset.range 35, wA (292 + j)) ≤ (35 : ℝ) * 0.00004429 := by
    have hterm : ∀ j ∈ Finset.range 35, wA (292 + j) ≤ (0.00004429 : ℝ) := by
      intro j hj
      have hjlt : j < 35 := Finset.mem_range.mp hj
      have hle : (292 : ℕ) ≤ 292 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 292) hle
      have hb : wA (292 : ℕ) ≤ (0.00004429 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 35, wA (292 + j)) ≤ ∑ _j ∈ Finset.range 35, (0.00004429 : ℝ) := Finset.sum_le_sum hterm
      _ = (35 : ℝ) * 0.00004429 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC39 : (∑ j ∈ Finset.range 35, wC (292 + j)) ≤ (35 : ℝ) * 0.00002057 := by
    have hterm : ∀ j ∈ Finset.range 35, wC (292 + j) ≤ (0.00002057 : ℝ) := by
      intro j hj
      have hjlt : j < 35 := Finset.mem_range.mp hj
      have hle : (292 : ℕ) ≤ 292 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 292) hle
      have hb : wC (292 : ℕ) ≤ (0.00002057 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 35, wC (292 + j)) ≤ ∑ _j ∈ Finset.range 35, (0.00002057 : ℝ) := Finset.sum_le_sum hterm
      _ = (35 : ℝ) * 0.00002057 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA40 : (∑ j ∈ Finset.range 39, wA (327 + j)) ≤ (39 : ℝ) * 0.00003576 := by
    have hterm : ∀ j ∈ Finset.range 39, wA (327 + j) ≤ (0.00003576 : ℝ) := by
      intro j hj
      have hjlt : j < 39 := Finset.mem_range.mp hj
      have hle : (327 : ℕ) ≤ 327 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 327) hle
      have hb : wA (327 : ℕ) ≤ (0.00003576 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 39, wA (327 + j)) ≤ ∑ _j ∈ Finset.range 39, (0.00003576 : ℝ) := Finset.sum_le_sum hterm
      _ = (39 : ℝ) * 0.00003576 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC40 : (∑ j ∈ Finset.range 39, wC (327 + j)) ≤ (39 : ℝ) * 0.0000166 := by
    have hterm : ∀ j ∈ Finset.range 39, wC (327 + j) ≤ (0.0000166 : ℝ) := by
      intro j hj
      have hjlt : j < 39 := Finset.mem_range.mp hj
      have hle : (327 : ℕ) ≤ 327 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 327) hle
      have hb : wC (327 : ℕ) ≤ (0.0000166 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 39, wC (327 + j)) ≤ ∑ _j ∈ Finset.range 39, (0.0000166 : ℝ) := Finset.sum_le_sum hterm
      _ = (39 : ℝ) * 0.0000166 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA41 : (∑ j ∈ Finset.range 44, wA (366 + j)) ≤ (44 : ℝ) * 0.00002889 := by
    have hterm : ∀ j ∈ Finset.range 44, wA (366 + j) ≤ (0.00002889 : ℝ) := by
      intro j hj
      have hjlt : j < 44 := Finset.mem_range.mp hj
      have hle : (366 : ℕ) ≤ 366 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 366) hle
      have hb : wA (366 : ℕ) ≤ (0.00002889 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 44, wA (366 + j)) ≤ ∑ _j ∈ Finset.range 44, (0.00002889 : ℝ) := Finset.sum_le_sum hterm
      _ = (44 : ℝ) * 0.00002889 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC41 : (∑ j ∈ Finset.range 44, wC (366 + j)) ≤ (44 : ℝ) * 0.00001342 := by
    have hterm : ∀ j ∈ Finset.range 44, wC (366 + j) ≤ (0.00001342 : ℝ) := by
      intro j hj
      have hjlt : j < 44 := Finset.mem_range.mp hj
      have hle : (366 : ℕ) ≤ 366 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 366) hle
      have hb : wC (366 : ℕ) ≤ (0.00001342 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 44, wC (366 + j)) ≤ ∑ _j ∈ Finset.range 44, (0.00001342 : ℝ) := Finset.sum_le_sum hterm
      _ = (44 : ℝ) * 0.00001342 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA42 : (∑ j ∈ Finset.range 49, wA (410 + j)) ≤ (49 : ℝ) * 0.00002331 := by
    have hterm : ∀ j ∈ Finset.range 49, wA (410 + j) ≤ (0.00002331 : ℝ) := by
      intro j hj
      have hjlt : j < 49 := Finset.mem_range.mp hj
      have hle : (410 : ℕ) ≤ 410 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 410) hle
      have hb : wA (410 : ℕ) ≤ (0.00002331 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 49, wA (410 + j)) ≤ ∑ _j ∈ Finset.range 49, (0.00002331 : ℝ) := Finset.sum_le_sum hterm
      _ = (49 : ℝ) * 0.00002331 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC42 : (∑ j ∈ Finset.range 49, wC (410 + j)) ≤ (49 : ℝ) * 0.00001082 := by
    have hterm : ∀ j ∈ Finset.range 49, wC (410 + j) ≤ (0.00001082 : ℝ) := by
      intro j hj
      have hjlt : j < 49 := Finset.mem_range.mp hj
      have hle : (410 : ℕ) ≤ 410 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 410) hle
      have hb : wC (410 : ℕ) ≤ (0.00001082 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 49, wC (410 + j)) ≤ ∑ _j ∈ Finset.range 49, (0.00001082 : ℝ) := Finset.sum_le_sum hterm
      _ = (49 : ℝ) * 0.00001082 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA43 : (∑ j ∈ Finset.range 55, wA (459 + j)) ≤ (55 : ℝ) * 0.00001883 := by
    have hterm : ∀ j ∈ Finset.range 55, wA (459 + j) ≤ (0.00001883 : ℝ) := by
      intro j hj
      have hjlt : j < 55 := Finset.mem_range.mp hj
      have hle : (459 : ℕ) ≤ 459 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 459) hle
      have hb : wA (459 : ℕ) ≤ (0.00001883 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 55, wA (459 + j)) ≤ ∑ _j ∈ Finset.range 55, (0.00001883 : ℝ) := Finset.sum_le_sum hterm
      _ = (55 : ℝ) * 0.00001883 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC43 : (∑ j ∈ Finset.range 55, wC (459 + j)) ≤ (55 : ℝ) * 0.00000874 := by
    have hterm : ∀ j ∈ Finset.range 55, wC (459 + j) ≤ (0.00000874 : ℝ) := by
      intro j hj
      have hjlt : j < 55 := Finset.mem_range.mp hj
      have hle : (459 : ℕ) ≤ 459 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 459) hle
      have hb : wC (459 : ℕ) ≤ (0.00000874 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 55, wC (459 + j)) ≤ ∑ _j ∈ Finset.range 55, (0.00000874 : ℝ) := Finset.sum_le_sum hterm
      _ = (55 : ℝ) * 0.00000874 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA44 : (∑ j ∈ Finset.range 62, wA (514 + j)) ≤ (62 : ℝ) * 0.0000152 := by
    have hterm : ∀ j ∈ Finset.range 62, wA (514 + j) ≤ (0.0000152 : ℝ) := by
      intro j hj
      have hjlt : j < 62 := Finset.mem_range.mp hj
      have hle : (514 : ℕ) ≤ 514 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 514) hle
      have hb : wA (514 : ℕ) ≤ (0.0000152 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 62, wA (514 + j)) ≤ ∑ _j ∈ Finset.range 62, (0.0000152 : ℝ) := Finset.sum_le_sum hterm
      _ = (62 : ℝ) * 0.0000152 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC44 : (∑ j ∈ Finset.range 62, wC (514 + j)) ≤ (62 : ℝ) * 0.00000705 := by
    have hterm : ∀ j ∈ Finset.range 62, wC (514 + j) ≤ (0.00000705 : ℝ) := by
      intro j hj
      have hjlt : j < 62 := Finset.mem_range.mp hj
      have hle : (514 : ℕ) ≤ 514 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 514) hle
      have hb : wC (514 : ℕ) ≤ (0.00000705 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 62, wC (514 + j)) ≤ ∑ _j ∈ Finset.range 62, (0.00000705 : ℝ) := Finset.sum_le_sum hterm
      _ = (62 : ℝ) * 0.00000705 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA45 : (∑ j ∈ Finset.range 69, wA (576 + j)) ≤ (69 : ℝ) * 0.00001225 := by
    have hterm : ∀ j ∈ Finset.range 69, wA (576 + j) ≤ (0.00001225 : ℝ) := by
      intro j hj
      have hjlt : j < 69 := Finset.mem_range.mp hj
      have hle : (576 : ℕ) ≤ 576 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 576) hle
      have hb : wA (576 : ℕ) ≤ (0.00001225 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 69, wA (576 + j)) ≤ ∑ _j ∈ Finset.range 69, (0.00001225 : ℝ) := Finset.sum_le_sum hterm
      _ = (69 : ℝ) * 0.00001225 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC45 : (∑ j ∈ Finset.range 69, wC (576 + j)) ≤ (69 : ℝ) * 0.00000569 := by
    have hterm : ∀ j ∈ Finset.range 69, wC (576 + j) ≤ (0.00000569 : ℝ) := by
      intro j hj
      have hjlt : j < 69 := Finset.mem_range.mp hj
      have hle : (576 : ℕ) ≤ 576 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 576) hle
      have hb : wC (576 : ℕ) ≤ (0.00000569 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 69, wC (576 + j)) ≤ ∑ _j ∈ Finset.range 69, (0.00000569 : ℝ) := Finset.sum_le_sum hterm
      _ = (69 : ℝ) * 0.00000569 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA46 : (∑ j ∈ Finset.range 77, wA (645 + j)) ≤ (77 : ℝ) * 0.00000989 := by
    have hterm : ∀ j ∈ Finset.range 77, wA (645 + j) ≤ (0.00000989 : ℝ) := by
      intro j hj
      have hjlt : j < 77 := Finset.mem_range.mp hj
      have hle : (645 : ℕ) ≤ 645 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 645) hle
      have hb : wA (645 : ℕ) ≤ (0.00000989 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 77, wA (645 + j)) ≤ ∑ _j ∈ Finset.range 77, (0.00000989 : ℝ) := Finset.sum_le_sum hterm
      _ = (77 : ℝ) * 0.00000989 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC46 : (∑ j ∈ Finset.range 77, wC (645 + j)) ≤ (77 : ℝ) * 0.00000459 := by
    have hterm : ∀ j ∈ Finset.range 77, wC (645 + j) ≤ (0.00000459 : ℝ) := by
      intro j hj
      have hjlt : j < 77 := Finset.mem_range.mp hj
      have hle : (645 : ℕ) ≤ 645 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 645) hle
      have hb : wC (645 : ℕ) ≤ (0.00000459 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 77, wC (645 + j)) ≤ ∑ _j ∈ Finset.range 77, (0.00000459 : ℝ) := Finset.sum_le_sum hterm
      _ = (77 : ℝ) * 0.00000459 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA47 : (∑ j ∈ Finset.range 87, wA (722 + j)) ≤ (87 : ℝ) * 0.00000799 := by
    have hterm : ∀ j ∈ Finset.range 87, wA (722 + j) ≤ (0.00000799 : ℝ) := by
      intro j hj
      have hjlt : j < 87 := Finset.mem_range.mp hj
      have hle : (722 : ℕ) ≤ 722 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 722) hle
      have hb : wA (722 : ℕ) ≤ (0.00000799 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 87, wA (722 + j)) ≤ ∑ _j ∈ Finset.range 87, (0.00000799 : ℝ) := Finset.sum_le_sum hterm
      _ = (87 : ℝ) * 0.00000799 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC47 : (∑ j ∈ Finset.range 87, wC (722 + j)) ≤ (87 : ℝ) * 0.00000371 := by
    have hterm : ∀ j ∈ Finset.range 87, wC (722 + j) ≤ (0.00000371 : ℝ) := by
      intro j hj
      have hjlt : j < 87 := Finset.mem_range.mp hj
      have hle : (722 : ℕ) ≤ 722 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 722) hle
      have hb : wC (722 : ℕ) ≤ (0.00000371 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 87, wC (722 + j)) ≤ ∑ _j ∈ Finset.range 87, (0.00000371 : ℝ) := Finset.sum_le_sum hterm
      _ = (87 : ℝ) * 0.00000371 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA48 : (∑ j ∈ Finset.range 97, wA (809 + j)) ≤ (97 : ℝ) * 0.00000644 := by
    have hterm : ∀ j ∈ Finset.range 97, wA (809 + j) ≤ (0.00000644 : ℝ) := by
      intro j hj
      have hjlt : j < 97 := Finset.mem_range.mp hj
      have hle : (809 : ℕ) ≤ 809 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 809) hle
      have hb : wA (809 : ℕ) ≤ (0.00000644 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 97, wA (809 + j)) ≤ ∑ _j ∈ Finset.range 97, (0.00000644 : ℝ) := Finset.sum_le_sum hterm
      _ = (97 : ℝ) * 0.00000644 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC48 : (∑ j ∈ Finset.range 97, wC (809 + j)) ≤ (97 : ℝ) * 0.00000299 := by
    have hterm : ∀ j ∈ Finset.range 97, wC (809 + j) ≤ (0.00000299 : ℝ) := by
      intro j hj
      have hjlt : j < 97 := Finset.mem_range.mp hj
      have hle : (809 : ℕ) ≤ 809 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 809) hle
      have hb : wC (809 : ℕ) ≤ (0.00000299 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 97, wC (809 + j)) ≤ ∑ _j ∈ Finset.range 97, (0.00000299 : ℝ) := Finset.sum_le_sum hterm
      _ = (97 : ℝ) * 0.00000299 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA49 : (∑ j ∈ Finset.range 109, wA (906 + j)) ≤ (109 : ℝ) * 0.0000052 := by
    have hterm : ∀ j ∈ Finset.range 109, wA (906 + j) ≤ (0.0000052 : ℝ) := by
      intro j hj
      have hjlt : j < 109 := Finset.mem_range.mp hj
      have hle : (906 : ℕ) ≤ 906 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 906) hle
      have hb : wA (906 : ℕ) ≤ (0.0000052 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 109, wA (906 + j)) ≤ ∑ _j ∈ Finset.range 109, (0.0000052 : ℝ) := Finset.sum_le_sum hterm
      _ = (109 : ℝ) * 0.0000052 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC49 : (∑ j ∈ Finset.range 109, wC (906 + j)) ≤ (109 : ℝ) * 0.00000242 := by
    have hterm : ∀ j ∈ Finset.range 109, wC (906 + j) ≤ (0.00000242 : ℝ) := by
      intro j hj
      have hjlt : j < 109 := Finset.mem_range.mp hj
      have hle : (906 : ℕ) ≤ 906 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 906) hle
      have hb : wC (906 : ℕ) ≤ (0.00000242 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 109, wC (906 + j)) ≤ ∑ _j ∈ Finset.range 109, (0.00000242 : ℝ) := Finset.sum_le_sum hterm
      _ = (109 : ℝ) * 0.00000242 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbA50 : (∑ j ∈ Finset.range 9, wA (1015 + j)) ≤ (9 : ℝ) * 0.00000419 := by
    have hterm : ∀ j ∈ Finset.range 9, wA (1015 + j) ≤ (0.00000419 : ℝ) := by
      intro j hj
      have hjlt : j < 9 := Finset.mem_range.mp hj
      have hle : (1015 : ℕ) ≤ 1015 + j := Nat.le_add_right _ _
      have hm := wA_antitone (by norm_num : (1:ℕ) ≤ 1015) hle
      have hb : wA (1015 : ℕ) ≤ (0.00000419 : ℝ) := by
        apply wA_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 9, wA (1015 + j)) ≤ ∑ _j ∈ Finset.range 9, (0.00000419 : ℝ) := Finset.sum_le_sum hterm
      _ = (9 : ℝ) * 0.00000419 := by simp [Finset.sum_const, nsmul_eq_mul]

  have hbC50 : (∑ j ∈ Finset.range 9, wC (1015 + j)) ≤ (9 : ℝ) * 0.00000195 := by
    have hterm : ∀ j ∈ Finset.range 9, wC (1015 + j) ≤ (0.00000195 : ℝ) := by
      intro j hj
      have hjlt : j < 9 := Finset.mem_range.mp hj
      have hle : (1015 : ℕ) ≤ 1015 + j := Nat.le_add_right _ _
      have hm := wC_antitone (by norm_num : (1:ℕ) ≤ 1015) hle
      have hb : wC (1015 : ℕ) ≤ (0.00000195 : ℝ) := by
        apply wC_le_of <;> norm_num
      exact le_trans hm hb
    calc
      (∑ j ∈ Finset.range 9, wC (1015 + j)) ≤ ∑ _j ∈ Finset.range 9, (0.00000195 : ℝ) := Finset.sum_le_sum hterm
      _ = (9 : ℝ) * 0.00000195 := by simp [Finset.sum_const, nsmul_eq_mul]

  let lens : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5,5,6,6,7,8,9,10,11,13,14,16,18,20,22,25,28,31,35,39,44,49,55,62,69,77,87,97,109,9]
  have hheadA : (∑ l ∈ Finset.range 1024, wA l) ≤ (1.28 : ℝ) := by
    have hsplit : (∑ l ∈ Finset.range 1024, wA l) = chunkSum wA 1 lens := by
      have h1 := Finset.sum_range_add wA 1 1023
      norm_num at h1
      rw [h1, chunkSum_eq]
      simp [wA, lens]
    rw [hsplit]
    simp only [chunkSum, lens]
    linarith [hbA0,hbA1,hbA2,hbA3,hbA4,hbA5,hbA6,hbA7,hbA8,hbA9,hbA10,hbA11,hbA12,hbA13,hbA14,hbA15,hbA16,hbA17,hbA18,hbA19,hbA20,hbA21,hbA22,hbA23,hbA24,hbA25,hbA26,hbA27,hbA28,hbA29,hbA30,hbA31,hbA32,hbA33,hbA34,hbA35,hbA36,hbA37,hbA38,hbA39,hbA40,hbA41,hbA42,hbA43,hbA44,hbA45,hbA46,hbA47,hbA48,hbA49,hbA50]
  have hheadC : (∑ l ∈ Finset.range 1024, wC l) ≤ (0.756 : ℝ) := by
    have hsplit : (∑ l ∈ Finset.range 1024, wC l) = chunkSum wC 1 lens := by
      have h1 := Finset.sum_range_add wC 1 1023
      norm_num at h1
      rw [h1, chunkSum_eq]
      simp [wC, lens]
    rw [hsplit]
    simp only [chunkSum, lens]
    linarith [hbC0,hbC1,hbC2,hbC3,hbC4,hbC5,hbC6,hbC7,hbC8,hbC9,hbC10,hbC11,hbC12,hbC13,hbC14,hbC15,hbC16,hbC17,hbC18,hbC19,hbC20,hbC21,hbC22,hbC23,hbC24,hbC25,hbC26,hbC27,hbC28,hbC29,hbC30,hbC31,hbC32,hbC33,hbC34,hbC35,hbC36,hbC37,hbC38,hbC39,hbC40,hbC41,hbC42,hbC43,hbC44,hbC45,hbC46,hbC47,hbC48,hbC49,hbC50]
  exact ⟨hheadA, hheadC⟩

lemma tsum_wA_le : (∑' k : ℕ, wA k) ≤ (13/10 : ℝ) := by
  have hs := summable_wA.sum_add_tsum_nat_add 1024
  rw [← hs]
  calc
    (∑ k ∈ Finset.range 1024, wA k) + (∑' k : ℕ, wA (k + 1024))
        ≤ (1.28 : ℝ) + (2/125 : ℝ) := add_le_add head_bounds.1 tsum_tail_wA_le
    _ ≤ (13/10 : ℝ) := by norm_num

lemma tsum_wC_le : (∑' k : ℕ, wC k) ≤ (153/200 : ℝ) := by
  have hs := summable_wC.sum_add_tsum_nat_add 1024
  rw [← hs]
  calc
    (∑ k ∈ Finset.range 1024, wC k) + (∑' k : ℕ, wC (k + 1024))
        ≤ (0.756 : ℝ) + (1/125 : ℝ) := add_le_add head_bounds.2 tsum_tail_wC_le
    _ ≤ (153/200 : ℝ) := by norm_num

def listWeight {γ : Type*} (w : γ → ℝ) (l : List γ) : ℝ :=
  (l.map w).prod

lemma summable_fin_prod_tsum {γ : Type*} {w : γ → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Summable w) :
    ∀ n : ℕ,
      Summable (fun f : Fin n → γ => ∏ i, w (f i)) ∧
      (∑' f : Fin n → γ, ∏ i, w (f i)) = (∑' x, w x) ^ n := by
  intro n
  induction n with
  | zero =>
      haveI : Unique (Fin 0 → γ) := inferInstance
      constructor
      · exact Summable.of_finite
      · simp
  | succ n ih =>
      have ihs : Summable (fun f : Fin n → γ => ∏ i, w (f i)) := ih.1
      have iht : (∑' f : Fin n → γ, ∏ i, w (f i)) = (∑' x, w x) ^ n := ih.2
      have htail0 : ∀ f : Fin n → γ, 0 ≤ ∏ i, w (f i) :=
        fun f => Finset.prod_nonneg (fun i _ => hw0 _)
      have hpair : Summable (fun p : γ × (Fin n → γ) => w p.1 * ∏ i, w (p.2 i)) :=
        Summable.mul_of_nonneg (f := w) (g := fun f : Fin n → γ => ∏ i, w (f i)) hw ihs hw0 htail0
      let e : (γ × (Fin n → γ)) ≃ (Fin (n + 1) → γ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => γ)
      have hcomp : (fun f : Fin (n + 1) → γ => ∏ i, w (f i)) ∘ ⇑e =
          (fun p : γ × (Fin n → γ) => w p.1 * ∏ i, w (p.2 i)) := by
        funext p
        simp [e, Fin.prod_univ_succ]
      have hsumm : Summable (fun f : Fin (n + 1) → γ => ∏ i, w (f i)) := by
        rw [← e.summable_iff]
        rw [hcomp]
        exact hpair
      constructor
      · exact hsumm
      · rw [← e.tsum_eq]
        change (∑' c : γ × (Fin n → γ), ((fun f : Fin (n + 1) → γ => ∏ i, w (f i)) ∘ e) c)
          = (∑' x, w x) ^ (n + 1)
        rw [hcomp]
        have hts := Summable.tsum_mul_tsum hw ihs hpair
        rw [← hts, iht]
        ring

lemma summable_list_prod {γ : Type*} {w : γ → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Summable w) (hlt : (∑' x, w x) < 1) :
    Summable (listWeight w) := by
  let e := List.equivSigmaTuple (α := γ)
  rw [← e.symm.summable_iff]
  have hfun : (listWeight w) ∘ ⇑e.symm =
      (fun s : (n : ℕ) × (Fin n → γ) => ∏ i : Fin s.1, w (s.2 i)) := by
    funext s
    rcases s with ⟨n, f⟩
    simp [listWeight, e, List.equivSigmaTuple, List.map_ofFn, List.prod_ofFn]
  rw [hfun]
  have hnonneg : ∀ s : (n : ℕ) × (Fin n → γ), 0 ≤ ∏ i : Fin s.1, w (s.2 i) :=
    fun s => Finset.prod_nonneg (fun i _ => hw0 _)
  rw [summable_sigma_of_nonneg hnonneg]
  constructor
  · intro n
    exact (summable_fin_prod_tsum hw0 hw n).1
  · have hpow : (fun n : ℕ => ∑' f : Fin n → γ, ∏ i, w (f i)) =
        (fun n : ℕ => (∑' x, w x) ^ n) := by
      funext n
      exact (summable_fin_prod_tsum hw0 hw n).2
    rw [hpow]
    exact summable_geometric_of_lt_one (tsum_nonneg hw0) hlt

abbrev WordCode := Bool × (List (ℕ × ℕ) × Option ℕ)

def decodeRunsAux (start : Bool) (pairs : List (ℕ × ℕ)) (tail : Option ℕ) : List (Bool × ℕ) :=
  pairs.flatMap (fun q => [(start, q.1), (!start, q.2)]) ++
    (match tail with | none => [] | some ℓ => [(start, ℓ)])

def decodeCode (c : WordCode) : List Bool :=
  expandRuns (decodeRunsAux c.1 c.2.1 c.2.2)

def encodePairs : List (Bool × ℕ) → List (ℕ × ℕ) × Option ℕ
  | [] => ([], none)
  | [(_, ℓ)] => ([], some ℓ)
  | (_, ℓ1) :: (_, ℓ2) :: rest =>
      let r := encodePairs rest
      ((ℓ1, ℓ2) :: r.1, r.2)

def codeOf (w : List Bool) : WordCode :=
  match runsOf w with
  | [] => (false, ([], none))
  | p :: t => (p.1, encodePairs (p :: t))

def MatchFrom (start : Bool) : List (Bool × ℕ) → Prop
  | [] => True
  | (b, _) :: t => b = start ∧ MatchFrom (!start) t

lemma matchFrom_of_altFrom {prev : Bool} {rs : List (Bool × ℕ)}
    (h : AltFrom prev rs) : MatchFrom (!prev) rs := by
  induction rs generalizing prev with
  | nil => simp [MatchFrom]
  | cons p t ih =>
      rcases p with ⟨b, ℓ⟩
      rcases h with ⟨hne, hℓ, ht⟩
      have hb : b = !prev := by cases b <;> cases prev <;> simp_all
      refine ⟨hb, ?_⟩
      have hrec := ih ht
      simpa [hb] using hrec

lemma decodeRuns_encodePairs : ∀ (rs : List (Bool × ℕ)) (start : Bool),
    MatchFrom start rs ->
      decodeRunsAux start (encodePairs rs).1 (encodePairs rs).2 = rs := by
  intro rs
  induction rs using List.twoStepInduction with
  | nil =>
      intro start hm
      simp [encodePairs, decodeRunsAux]
  | singleton p =>
      intro start hm
      rcases p with ⟨b, ℓ⟩
      rcases hm with ⟨hb, _⟩
      subst b
      simp [encodePairs, decodeRunsAux]
  | cons_cons p q rest ihrest ihcons =>
      intro start hm
      rcases p with ⟨b, ℓ⟩
      rcases q with ⟨b2, ℓ2⟩
      rcases hm with ⟨hb1, hrest1⟩
      rcases hrest1 with ⟨hb2, hrest2⟩
      have hrest2' : MatchFrom start rest := by
        cases start <;> simpa using hrest2
      have ihrec := ihrest start hrest2'
      simp only [encodePairs, hb1, hb2]
      simpa [decodeRunsAux] using ihrec

lemma decodeCode_codeOf (w : List Bool) : decodeCode (codeOf w) = w := by
  unfold decodeCode codeOf
  cases h : runsOf w with
  | nil =>
      have hw : w = [] := by
        have hh := expandRuns_runsOf w
        rw [h] at hh
        simpa [expandRuns] using hh.symm
      subst hw
      simp [expandRuns, decodeRunsAux]
  | cons p t =>
      rcases p with ⟨b, ℓ⟩
      have halt : AltRuns ((b, ℓ) :: t) := by
        rw [← h]; exact runsOf_alt
      rcases halt with ⟨hℓ, htail⟩
      have hm : MatchFrom b ((b, ℓ) :: t) := ⟨rfl, matchFrom_of_altFrom htail⟩
      have hdec := decodeRuns_encodePairs ((b, ℓ) :: t) b hm
      have hgoal : expandRuns (decodeRunsAux b (encodePairs ((b, ℓ) :: t)).1
          (encodePairs ((b, ℓ) :: t)).2) = w := by
        rw [hdec]
        have hrr := expandRuns_runsOf w
        rw [h] at hrr
        exact hrr
      simpa [h] using hgoal

noncomputable def pairWeight (start : Bool) (q : ℕ × ℕ) : ℝ :=
  if start then wA q.1 * wC q.2 else wC q.1 * wA q.2

noncomputable def tailWeight (start : Bool) : Option ℕ → ℝ
  | none => 1
  | some ℓ => if start then wA ℓ else wC ℓ

noncomputable def codeWeight (c : WordCode) : ℝ :=
  ((c.2.1.map (pairWeight c.1)).prod) * tailWeight c.1 c.2.2


lemma runProd_eq_encode_weight : ∀ (rs : List (Bool × ℕ)) (start : Bool),
    MatchFrom start rs →
      (rs.map runWeight).prod =
        (((encodePairs rs).1.map (pairWeight start)).prod) *
          tailWeight start (encodePairs rs).2 := by
  intro rs
  induction rs using List.twoStepInduction with
  | nil =>
      intro start hm
      simp [encodePairs, tailWeight]
  | singleton p =>
      intro start hm
      rcases p with ⟨b, ℓ⟩
      rcases hm with ⟨hb, _⟩
      subst b
      cases start <;> simp [encodePairs, runWeight, tailWeight]
  | cons_cons p q rest ihrest ihcons =>
      intro start hm
      rcases p with ⟨b, ℓ⟩
      rcases q with ⟨b2, ℓ2⟩
      rcases hm with ⟨hb1, hrest1⟩
      rcases hrest1 with ⟨hb2, hrest2⟩
      have hrest2' : MatchFrom start rest := by
        cases start <;> simpa using hrest2
      have ihrec := ihrest start hrest2'
      have hpair : runWeight (b, ℓ) * runWeight (b2, ℓ2) =
          pairWeight start (ℓ, ℓ2) := by
        rw [hb1, hb2]
        cases start <;> simp [runWeight, pairWeight]
      simp only [encodePairs, List.map_cons, List.prod_cons]
      rw [← mul_assoc, hpair, ihrec]
      ac_rfl

lemma codeWeight_codeOf (w : List Bool) :
    codeWeight (codeOf w) = ((runsOf w).map runWeight).prod := by
  unfold codeOf codeWeight
  cases h : runsOf w with
  | nil => simp [tailWeight]
  | cons p t =>
      rcases p with ⟨b, ℓ⟩
      have halt : AltRuns ((b, ℓ) :: t) := by
        rw [← h]; exact runsOf_alt
      rcases halt with ⟨hℓ, htail⟩
      have hm : MatchFrom b ((b, ℓ) :: t) := ⟨rfl, matchFrom_of_altFrom htail⟩
      have heq := runProd_eq_encode_weight ((b, ℓ) :: t) b hm
      simpa [h] using heq.symm

lemma height_rpow_le_codeWeight (w : List Bool) :
    height w ^ (-ssig) ≤ codeWeight (codeOf w) := by
  by_cases hw : w = []
  · subst hw
    have h1 : height [] = heightR seed := by
      rw [height_eq_heightR]; rfl
    rw [h1]
    have hseed : heightR seed = 5 := by
      simp [heightR, seed]; norm_num
    rw [hseed]
    have hneg : -ssig ≤ 0 := neg_nonpos.mpr (le_of_lt (by unfold ssig; norm_num))
    have hle : (5:ℝ) ^ (-ssig) ≤ (1:ℝ) ^ (-ssig) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) hneg
    have hcode : codeWeight (codeOf []) = 1 := by
      simp [codeOf, runsOf, codeWeight, tailWeight]
    rw [hcode]
    simpa using hle
  · have hnonempty : runsOf w ≠ [] := by
      intro h
      have hh := expandRuns_runsOf w
      rw [h] at hh
      simp [expandRuns] at hh
      exact hw hh
    have halt := runsOf_alt (w := w)
    have hrun := height_rpow_le_runProd halt hnonempty
    have hstate : wordState w = runFold (runsOf w) seed := by
      have hh := wordState_expandRuns (runsOf w)
      rw [expandRuns_runsOf w] at hh
      exact hh
    have hheight : height w = heightR (runFold (runsOf w) seed) := by
      rw [height_eq_heightR, hstate]
    have hcode := codeWeight_codeOf w
    rw [hheight, hcode]
    exact hrun

def optionEquivNat : Option ℕ ≃ ℕ where
  toFun
    | none => 0
    | some n => n + 1
  invFun
    | 0 => none
    | n + 1 => some n
  left_inv := by intro o; cases o <;> rfl
  right_inv := by intro n; cases n <;> rfl

lemma tailWeight_nonneg (start : Bool) : ∀ o : Option ℕ, 0 ≤ tailWeight start o := by
  intro o
  cases o with
  | none => simp [tailWeight]
  | some ℓ =>
      simp only [tailWeight]
      cases start with
      | false => simpa using wC_nonneg ℓ
      | true => simpa using wA_nonneg ℓ

lemma tailWeight_summable (start : Bool) : Summable (tailWeight start) := by
  let w : ℕ → ℝ := if start then wA else wC
  have hw : Summable w := by
    by_cases hs : start
    · simp [w, hs, summable_wA]
    · simp [w, hs, summable_wC]
  have hshift : Summable (fun n : ℕ => tailWeight start (optionEquivNat.symm (n+1))) := by
    convert hw using 1
    funext n
    cases start <;> simp [optionEquivNat, tailWeight, w]
  have hcomp : Summable (fun n : ℕ => tailWeight start (optionEquivNat.symm n)) :=
    (summable_nat_add_iff 1).mp hshift
  exact (optionEquivNat.symm.summable_iff (f := tailWeight start)).mp hcomp

lemma pairWeight_nonneg (start : Bool) (q : ℕ × ℕ) : 0 ≤ pairWeight start q := by
  unfold pairWeight
  split_ifs
  · exact mul_nonneg (wA_nonneg _) (wC_nonneg _)
  · exact mul_nonneg (wC_nonneg _) (wA_nonneg _)

lemma pairWeight_summable (start : Bool) : Summable (pairWeight start) := by
  cases start with
  | false =>
      change Summable (fun q : ℕ × ℕ => wC q.1 * wA q.2)
      exact Summable.mul_of_nonneg (f := wC) (g := wA) summable_wC summable_wA
        (wC_nonneg) (wA_nonneg)
  | true =>
      change Summable (fun q : ℕ × ℕ => wA q.1 * wC q.2)
      exact Summable.mul_of_nonneg (f := wA) (g := wC) summable_wA summable_wC
        (wA_nonneg) (wC_nonneg)

lemma tsum_pairWeight_eq (start : Bool) :
    (∑' q : ℕ × ℕ, pairWeight start q) =
      (∑' a : ℕ, wA a) * (∑' b : ℕ, wC b) := by
  cases start with
  | true =>
      have hpair : Summable (fun q : ℕ × ℕ => wA q.1 * wC q.2) :=
        Summable.mul_of_nonneg (f := wA) (g := wC) summable_wA summable_wC
          (wA_nonneg) (wC_nonneg)
      have h := Summable.tsum_mul_tsum summable_wA summable_wC hpair
      simpa [pairWeight] using h.symm
  | false =>
      have hpair : Summable (fun q : ℕ × ℕ => wC q.1 * wA q.2) :=
        Summable.mul_of_nonneg (f := wC) (g := wA) summable_wC summable_wA
          (wC_nonneg) (wA_nonneg)
      have h := Summable.tsum_mul_tsum summable_wC summable_wA hpair
      have hcomm : (∑' a : ℕ, wA a) * (∑' b : ℕ, wC b) =
          (∑' b : ℕ, wC b) * (∑' a : ℕ, wA a) := mul_comm _ _
      rw [hcomm]
      have hpw : (fun q : ℕ × ℕ => pairWeight false q) =
          (fun q : ℕ × ℕ => wC q.1 * wA q.2) := by
        funext q; simp [pairWeight]
      rw [hpw]
      exact h.symm

lemma tsum_pairWeight_le (start : Bool) :
    (∑' q : ℕ × ℕ, pairWeight start q) ≤ (199/200 : ℝ) := by
  rw [tsum_pairWeight_eq]
  have hAn : 0 ≤ (∑' a : ℕ, wA a) := tsum_nonneg (fun a => wA_nonneg a)
  have hCn : 0 ≤ (∑' a : ℕ, wC a) := tsum_nonneg (fun a => wC_nonneg a)
  calc
    (∑' a : ℕ, wA a) * (∑' b : ℕ, wC b)
        ≤ (13/10 : ℝ) * (153/200 : ℝ) :=
          mul_le_mul tsum_wA_le tsum_wC_le hCn (by linarith)
    _ = (1989/2000 : ℝ) := by norm_num
    _ ≤ (199/200 : ℝ) := by norm_num

lemma pairList_summable (start : Bool) :
    Summable (fun l : List (ℕ × ℕ) => (l.map (pairWeight start)).prod) := by
  apply summable_list_prod (w := pairWeight start) (pairWeight_nonneg start)
    (pairWeight_summable start)
  have h := tsum_pairWeight_le start
  linarith

lemma codeWeight_nonneg (c : WordCode) : 0 ≤ codeWeight c := by
  unfold codeWeight
  apply mul_nonneg
  · apply List.prod_nonneg
    intro r hr
    rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
    exact pairWeight_nonneg c.1 q
  · exact tailWeight_nonneg c.1 c.2.2

lemma codeWeight_summable : Summable codeWeight := by
  let F : Bool × (List (ℕ × ℕ) × Option ℕ) → ℝ := fun c =>
    ((c.2.1.map (pairWeight c.1)).prod) * tailWeight c.1 c.2.2
  change Summable F
  refine (summable_prod_of_nonneg (f := F) ?_).mpr ?_
  · intro c
    exact codeWeight_nonneg c
  · constructor
    · intro start
      have hlist : Summable (fun l : List (ℕ × ℕ) => (l.map (pairWeight start)).prod) :=
        pairList_summable start
      have htail : Summable (fun o : Option ℕ => tailWeight start o) :=
        tailWeight_summable start
      have hprod : Summable (fun p : List (ℕ × ℕ) × Option ℕ =>
          ((p.1.map (pairWeight start)).prod) * tailWeight start p.2) :=
        Summable.mul_of_nonneg
          (f := fun l : List (ℕ × ℕ) => (l.map (pairWeight start)).prod)
          (g := fun o : Option ℕ => tailWeight start o)
          hlist htail
          (fun l => List.prod_nonneg (fun r hr => by
            rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
            exact pairWeight_nonneg start q))
          (fun o => tailWeight_nonneg start o)
      simpa [F] using hprod
    · exact Summable.of_finite

lemma summable_height_rpow : Summable (fun w : List Bool => height w ^ (-ssig)) := by
  have hnonneg : ∀ w : List Bool, 0 ≤ height w ^ (-ssig) := by
    intro w
    apply Real.rpow_nonneg
    have hs : 0 ≤ ((wordState w).1 : ℝ)^2 + ((wordState w).2 : ℝ)^2 := by positivity
    simpa [height, heightR] using hs
  apply summable_of_sum_le hnonneg
  intro u
  classical
  let f : {w // w ∈ u} → WordCode := fun x => codeOf x.1
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hdec := congrArg decodeCode hxy
    change decodeCode (codeOf x.1) = decodeCode (codeOf y.1) at hdec
    rw [decodeCode_codeOf, decodeCode_codeOf] at hdec
    exact hdec
  have hsum1 : (∑ w ∈ u, height w ^ (-ssig)) ≤
      ∑ w ∈ u, codeWeight (codeOf w) := by
    apply Finset.sum_le_sum
    intro w hw
    exact height_rpow_le_codeWeight w
  have hsum2 : (∑ w ∈ u, codeWeight (codeOf w)) =
      ∑ c ∈ u.attach.image f, codeWeight c := by
    rw [← Finset.sum_attach u (fun w => codeWeight (codeOf w))]
    rw [← Finset.sum_image]
    intro x hx y hy hxy
    exact hinj hxy
  have hsum3 : (∑ c ∈ u.attach.image f, codeWeight c) ≤ ∑' c, codeWeight c :=
    codeWeight_summable.sum_le_tsum _ (fun c hc => codeWeight_nonneg c)
  calc
    (∑ w ∈ u, height w ^ (-ssig))
        ≤ ∑ w ∈ u, codeWeight (codeOf w) := hsum1
    _ = ∑ c ∈ u.attach.image f, codeWeight c := hsum2
    _ ≤ ∑' c, codeWeight c := hsum3

theorem parabolic_height_summable :
    Summable (fun w : List Bool => (height w) ^ (-(19/20 : ℝ))) := by
  have h := summable_height_rpow
  exact h

/-- The previous Round-26 exponent is weaker than the Round-27 bound. -/
lemma foldl_gen_pos (l : List Bool) :
    Pos (l.foldl (fun s b => gen b s) seed) := by
  suffices h : ∀ (l : List Bool) (s : Z2), Pos s →
      Pos (l.foldl (fun s b => gen b s) s) by
    exact h l seed seed_pos
  intro l
  induction l with
  | nil => intro s hs; exact hs
  | cons b t ih =>
      intro s hs
      exact ih (gen b s) (gen_pos hs)

lemma wordState_pos (w : List Bool) : Pos (wordState w) :=
  foldl_gen_pos w

lemma one_le_height (w : List Bool) : 1 ≤ height w := by
  have hpos := wordState_pos w
  rcases hpos with ⟨hm, hn, _⟩
  have hm1 : (1 : ℤ) ≤ (wordState w).1 := by omega
  have hn1 : (1 : ℤ) ≤ (wordState w).2 := by omega
  have hm1R : (1 : ℝ) ≤ ((wordState w).1 : ℝ) := by exact_mod_cast hm1
  have hn1R : (1 : ℝ) ≤ ((wordState w).2 : ℝ) := by exact_mod_cast hn1
  unfold height
  change (1 : ℝ) ≤ ((wordState w).1 : ℝ) ^ 2 + ((wordState w).2 : ℝ) ^ 2
  have hx2 : (1 : ℝ) ≤ ((wordState w).1 : ℝ) ^ 2 := by
    have := mul_le_mul hm1R hm1R (by norm_num) (by linarith)
    nlinarith
  have hy2 : 0 ≤ ((wordState w).2 : ℝ) ^ 2 := sq_nonneg _
  linarith

lemma height_rpow_49_50_le (w : List Bool) :
    height w ^ (-(49/50 : ℝ)) ≤ height w ^ (-(19/20 : ℝ)) := by
  exact Real.rpow_le_rpow_of_exponent_le (one_le_height w) (by norm_num)

theorem parabolic_height_summable_49_50 :
    Summable (fun w : List Bool => (height w) ^ (-(49/50 : ℝ))) := by
  refine Summable.of_nonneg_of_le
    (f := fun w : List Bool => height w ^ (-(19/20 : ℝ)))
    (g := fun w : List Bool => height w ^ (-(49/50 : ℝ))) ?_ ?_ parabolic_height_summable
  · intro w
    apply Real.rpow_nonneg
    unfold height
    positivity
  · intro w
    exact height_rpow_49_50_le w

end BerggrenZeta.Parabolic
