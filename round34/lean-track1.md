# Round 34 Track 1 Lean report: Brandt Hecke commutativity, general Gegenbauer tower, affine coboundary invariance

**Date:** 2027-01-01 (Round 34). **Projects:** `~/newmath/lean/berggren-zeta/` (Lean `v4.28.0`, now 24 modules) and `~/newmath/lean/prove2me-bridge/` (Lean `v4.33.1`, now 13 modules; 37 modules total). **Boundary:** `/home/raver1975/lean` was never modified (`git status --short` empty, exit 0); all edits are under `~/newmath/lean/{berggren-zeta,prove2me-bridge}` and `~/newmath/round34`.

## 1. Summary

- Added `BerggrenZeta/BrandtHeckeCommutativity.lean` (462 lines): explicit level-11 Brandt matrices `B2 = [[1,2],[3,0]]`, `B3 = [[2,2],[3,1]]`, `B5 = [[4,2],[3,3]]` for `B_{11,∞}`, pairwise commutativity, common Eisenstein/cusp right and left eigenvectors, traces/determinants, Ramanujan–Petersson bounds, and certified representation counts at `n = 5` tied to `QuaternionX011.repCount`.
- Added `BerggrenZeta/Gegenbauer24DTower.lean` (691 lines): general dimension `d ≥ 3` zonal Gegenbauer coefficients `cD d k m`, exact recurrence, formal `d`-dimensional Laplacian, general-`k` harmonicity `laplacianPoly_Zpoly`, explicit `d = 24` (`λ = 11`, Leech `Λ₂₄`) instantiation, and consistency with `E8HarmonicTower` at `d = 8`.
- Added `Prove2meBridge/AffineCoboundaryInvariance.lean` (362 lines): affine semidirect product `(M₁,t₁)*(M₂,t₂)=(M₁M₂,t₁+M₁t₂)`, associativity/identity/inverse, both conjugation signs, coboundary multiplicativity/conjugacy/fixed point, concrete Round-33 null-control data over `ℤ` and mod `p`.
- Updated `BerggrenZeta.lean`, `Prove2meBridge/NewmathLinks.lean`, both `scripts/check_axioms.lean`, and both READMEs.
- Both `lake build`s and both `lake env lean scripts/check_axioms.lean` runs exited `0`; no `sorry`, `admit`, `native_decide`, or new `axiom` occurs in the new files; all printed axioms are subsets of `[propext, Classical.choice, Quot.sound]`.
- Raw logs: `~/newmath/round34/output_round34_lean_track1_{berggren,bridge}_{build,axioms}.txt`; Brandt derivation script/output: `~/newmath/round34/brandt_level11_check.py`, `output_brandt_level11_check.txt`.

## 2. `BerggrenZeta/BrandtHeckeCommutativity.lean`

Namespace `BerggrenZeta.BrandtHeckeCommutativity`; imports `Mathlib` and `BerggrenZeta.QuaternionX011`.

**Explicit matrices** (classes ordered as in `QuaternionX011`: class 0 = principal `Q0`, class 1 = nonprincipal `Q1`):

```lean
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
def B2 : M2 := !![1, 2; 3, 0]
def B3 : M2 := !![2, 2; 3, 1]
def B5 : M2 := !![4, 2; 3, 3]
def a2 : ℤ := -2
def a3 : ℤ := -1
def a5 : ℤ := 1
def eisVec : Fin 2 → ℤ := ![1, 1]
def cuspVec : Fin 2 → ℤ := ![2, -3]
def eisDualVec : Fin 2 → ℤ := ![3, 2]
def cuspDualVec : Fin 2 → ℤ := ![1, -1]
```

**Derivation (exact quaternion/theta arithmetic).** For `p` prime, normalized class theta series satisfy `Θ_0(1)=|O^×|=4` (units `±1,±i`) and `Θ_1(1)=0`, and `(T_p Θ)_i(n)=Θ_i(pn)+p[p|n]Θ_i(n/p)=∑_j B(p)_{ij}Θ_j(n)`. Hence `B(p)_{i0}=r_{Q_i}(p)/4` and `B(p)_{i1}=p+1-B(p)_{i0}`. The exact box counts (`[-2,2]^4`) are `r_{Q0}(2,3,5)=(4,8,16)`, `r_{Q1}(2,3,5)=(12,12,12)`, giving first columns `(1,3)`, `(2,3)`, `(4,3)` and the matrices above. Independently, `brandt_level11_check.py` enumerated the `p+1` right ideals of index `p²` in both ideal classes (2-dim right-`O` submodules of `O/pO`, classified by normalized theta series at 1); its output reproduces `B(2)=[[1,2],[3,0]]`, `B(3)=[[2,2],[3,1]]`, `B(5)=[[4,2],[3,3]]` exactly.

**Formalized declarations (exact names):**
- pairwise commutativity: `B2_mul_B3_eq_B3_mul_B2`, `B2_mul_B5_eq_B5_mul_B2`, `B3_mul_B5_eq_B5_mul_B3`, bundled as `pairwise_commute`;
- right eigenvectors: `B2_mulVec_eisVec`, `B3_mulVec_eisVec`, `B5_mulVec_eisVec`, `common_eisenstein_eigenvector` (`B2*ᵥ(1,1)=3•(1,1)`, `B3*ᵥ(1,1)=4•(1,1)`, `B5*ᵥ(1,1)=6•(1,1)`); `B2_mulVec_cuspVec`, `B3_mulVec_cuspVec`, `B5_mulVec_cuspVec`, `common_cusp_eigenvector` (`B2*ᵥ(2,-3)=-2•(2,-3)`, `B3*ᵥ(2,-3)=-1•(2,-3)`, `B5*ᵥ(2,-3)=1•(2,-3)`); linear independence `eisVec_cuspVec_linIndep : Matrix.det !![1,2;1,-3] = -5`, `eisVec_cuspVec_linIndep_ne_zero`;
- left/theta-coefficient eigenvectors: `B2_transpose_mulVec_eisDual`, `B3_transpose_mulVec_eisDual`, `B5_transpose_mulVec_eisDual`, `common_eisenstein_left_eigenvector` (eigenvalues `3,4,6`), `B2_transpose_mulVec_cuspDual`, `B3_transpose_mulVec_cuspDual`, `B5_transpose_mulVec_cuspDual`, `common_cusp_left_eigenvector` (eigenvalues `-2,-1,1`);
- traces/determinants: `B2_trace=1`, `B2_det=-6`, `B3_trace=3`, `B3_det=-4`, `B5_trace=7`, `B5_det=6`, `trace_eq_p_add_one_add_ap`, `det_eq_p_add_one_mul_ap`;
- Ramanujan–Petersson: `ramanujan_petersson_2 : a2^2 ≤ 4*2`, `ramanujan_petersson_3 : a3^2 ≤ 4*3`, `ramanujan_petersson_5 : a5^2 ≤ 4*5`, `ramanujan_petersson_all`;
- `n = 5` counts: `repCount_Q0_5 : repCount Q0 5 = 16`, `repCount_Q1_5 : repCount Q1 5 = 12`, with box completeness `Q0_coord_bounds_of_eq_five`, `Q1_coord_bounds_of_eq_five` (all integer representations of 5 have coordinates in `[-2,2]^4`);
- theta vectors: `thetaAt1 = ![4,0]`, `thetaVec2 = ![4,12]`, `thetaVec3 = ![8,12]`, `thetaVec5 = ![16,12]`; `thetaVec2_eq_repCount`, `thetaVec3_eq_repCount`, `thetaVec5_eq_repCount`; `B2_mulVec_thetaAt1`, `B3_mulVec_thetaAt1`, `B5_mulVec_thetaAt1`; `B2_mulVec_thetaVec2_numeric : B2 *ᵥ ![4,12] = ![28,12]` and `B2_mulVec_thetaVec2` (the exact Hecke identity `B(2)Θ(2)=Θ(4)+2Θ(1)`).

**Directive corrections / normalization notes:**
- The suggested `B(2) = [[1,2],[2,1]]` is **not** the level-11 Brandt matrix. The exact matrices are `B(2)=[[1,2],[3,0]]`, `B(3)=[[2,2],[3,1]]`, `B(5)=[[4,2],[3,3]]`; all have row sums `p+1`, and traces `1, 3, 7 = p+1+a_p`. Column sums are `(4,2)`, `(5,3)`, `(7,5)`, not `(p+1,p+1)`.
- `(1,1)` is a right eigenvector of `B(p)` with eigenvalue `p+1`, but the Eisenstein **theta coefficient** vector is the left eigenvector `(3,2)` (proportional to `(3/5,2/5)`), while the cusp theta coefficient vector is `(1,-1)` (proportional to `(1/4,-1/4)`), matching `Θ(Q0)=E+(8/5)f11`, `Θ(Q1)=E-(12/5)f11`. The cusp right eigenvector is `(2,-3)`, not `(1,-1)`.
- Honest scope: only the finite matrix algebra, finite box counts, and their algebraic link to `QuaternionX011.repCount` are formalized. Analytic Hecke theory, theta modularity, and the all-`n` identification with `f11=η²η11²` remain classical inputs (first four coefficients are in `QuaternionX011`).

## 3. `BerggrenZeta/Gegenbauer24DTower.lean`

Namespace `BerggrenZeta.Gegenbauer24DTower`; imports `Mathlib` and `BerggrenZeta.E8HarmonicTower` (the latter only for the consistency lemma `cD_eight_eq_c`).

**Definitions and exact formulas:**
```lean
noncomputable def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rising x n * (x + n)
noncomputable def lambdaD (d : ℕ) : ℝ := ((d : ℝ) - 2) / 2
noncomputable def cD (d k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * ((rising (lambdaD d) (k - m) /
    ((Nat.factorial m : ℝ) * (Nat.factorial (k - 2 * m) : ℝ))) * (2 : ℝ) ^ (k - 2 * m))
```
Thus `cD d k m = (-1)^m (λ)_{k-m} 2^{k-2m}/(m!(k-2m)!)` with `λ=(d-2)/2`. For `d = 8`, `λ = 3`; for `d = 24`, `λ = 11`. The directive's formula sketch `factorial(k−m+d−3?)` is replaced by this exact rising-factorial form; `rising_three` and `cD_eight_eq_c : cD 8 k m = E8HarmonicTower.c k m` prove exact agreement with the existing `d = 8` module.

**Formalized declarations (exact names):**
- `cD_recurrence`: for `3 ≤ d` and `2(m+1) ≤ k`,
  `(k-2m)(k-2m-1) cD d k m + 2(m+1)(2k-2m+d-4) cD d k (m+1) = 0`. This confirms the directive recurrence exactly; at `d = 8` the factor is `2(m+1)(2k-2m+4)`, matching `E8HarmonicTower.c_recurrence_directive`.
- `V d := Fin d → ℝ`, `dot`, `normSq`, `Z d k u v`, `dotPoly`, `normSqPoly d`, `Zpoly d k u`, `eval_Zpoly`, `laplacianPoly d`.
- `laplacianPoly_monomial`: for unit `u : V d` (`∑ i, u i^2 = 1`) and `s = dotPoly u`, `r = normSqPoly d`,
  `Δ_d(s^a r^b) = a(a-1) s^{a-2} r^b + 2 b (2a + 2b + d - 2) s^a r^{b-1}`.
- **Main theorem** `laplacianPoly_Zpoly`:
  `∀ d k u, 3 ≤ d → (∑ i : Fin d, u i ^ 2 = 1) → laplacianPoly d (Zpoly d k u) = 0`.
  Pointwise form: `eval_laplacianPoly_Zpoly`.
- **Explicit `d = 24` instantiation:** `lambdaD_24 : lambdaD 24 = 11`, `c24`, `Z24`, `Zpoly24`, `laplacianPoly24`, `laplacianPoly_Zpoly24 : laplacianPoly24 (Zpoly24 k u) = 0` for all `k` and unit `u : Fin 24 → ℝ`, and `eval_laplacianPoly_Zpoly24`.
- Degree-2 `d = 24` witness: `P2_24 u v := 264 * (dot u v)^2 - 11 * normSq v`; `cD_24_2_0 : cD 24 2 0 = 264`, `cD_24_2_1 : cD 24 2 1 = -11`, `P2_24_eq_Z24 : P2_24 u v = Z24 2 u v`, and `laplacianPoly_P2_24 : laplacianPoly24 (C 264 * dotPoly u ^ 2 - 11 * normSqPoly 24) = 0`.
- `d = 8` consistency: `rising_three`, `cD_eight_eq_c`.

**Honest scope:** finite polynomial differential algebra only. No Leech-lattice construction, no analytic theta modularity/weighted theta identities, and no shell counts are claimed in Lean; `SymplecticHermiteLadder.lean` records cited Leech invariants. The `d = 24` proofs instantiate the generic theorem, so no large `Fin 24` polynomial expansion is kernel-reduced.

## 4. `Prove2meBridge/AffineCoboundaryInvariance.lean`

Namespace `AffineCoboundaryInvariance`; imports `Mathlib`. For any `[CommRing R]`:

```lean
abbrev Aff (R : Type*) [CommRing R] := Matrix (Fin 2) (Fin 2) R × (Fin 2 → R)
def mul (g h : Aff R) : Aff R := (g.1 * h.1, g.2 + g.1 *ᵥ h.2)
def one : Aff R := (1, 0)
noncomputable def inv (g : Aff R) : Aff R := (g.1.adjugate, -(g.1.adjugate *ᵥ g.2))
def translation (v : Fin 2 → R) : Aff R := (1, v)
def coboundary (M : Matrix (Fin 2) (Fin 2) R) (v0 : Fin 2 → R) : Fin 2 → R := (M - 1) *ᵥ v0
```
`Aff` is the full affine semidirect product on matrix pairs; restricting to `M.det = 1` gives `SL₂(R) ⋉ R²` (in particular `SL₂(ℤ) ⋉ ℤ²` and `SL₂(ZMod p) ⋉ (ZMod p)²`). `inv` uses `adjugate` and is a two-sided inverse exactly on `g.1.det = 1` (since `M * adjugate M = det M • 1` and `adjugate M * M = det M • 1`).

**Formalized declarations (exact names):**
- group axioms: `mul_assoc`, `one_mul`, `mul_one`, `mul_inv` (`g.1.det = 1 → mul g (inv g) = one`), `inv_mul` (`g.1.det = 1 → mul (inv g) g = one`); `det_mul`, `det_inv`;
- translations: `inv_translation : inv (translation v) = translation (-v)`, `mul_translation : mul g (translation v) = (g.1, g.2 + g.1 *ᵥ v)`, `translation_mul : mul (translation v) g = (g.1, v + g.2)`;
- conjugation:
  * `conj_left_translation`: `(I,v0) * (M,t) * (I,v0)⁻¹ = (M, t + (I - M) *ᵥ v0)`;
  * `conj_right_translation`: `(I,v0)⁻¹ * (M,t) * (I,v0) = (M, t + (M - I) *ᵥ v0)`;
  * `conj_right_eq_coboundary` and `conj_left_eq_neg_coboundary`;
- coboundary algebra: `coboundary_mul` (`(M,(M-I)v0)*(N,(N-I)v0)=(MN,(MN-I)v0)`), `coboundary_fixed_point` (`M*(-v0)+coboundary M v0=-v0`), `coboundary_eq_conj_right` (`(M,(M-I)v0)=(I,v0)⁻¹*(M,0)*(I,v0)`), `coboundary_zero`, `conj_coboundary_eq_linear`;
- concrete Round-33 data: `v0Null = ![1,2]`, `MA = [[2,-1],[1,0]]`, `MC = [[1,2],[0,1]]`, `MB = [[2,1],[1,0]]`; `MA_det = 1`, `MC_det = 1`, `MB_det = -1`; `coboundary_MA_v0Null = ![-1,-1]`, `coboundary_MC_v0Null = ![4,0]`, `coboundary_MA_mul_MC_v0Null = ![7,3]`, `coboundary_MA_mul_MC_sq_v0Null = ![15,7]`, `null_control_AC_mul`, `null_control_fixed_point_MA`, `null_control_fixed_point_MC`, `mul_inv_MA`;
- mod-`p`: `conj_right_mod_p` (for every `p : ℕ`, `Aff (ZMod p)`), `castVec5`, and `null_control_fixed_point_MA_mod5` (mod-5 fixed point `-v0 = ![4,3]`).

**Directive corrections / precision notes:**
- The directive's “conjugation by `(I,v0)` sends `(M,t)` to `(M, t+(M-I)v0)`” is **right** conjugation `(I,v0)⁻¹ * (M,t) * (I,v0)`. Left conjugation `(I,v0) * (M,t) * (I,v0)⁻¹` gives the opposite sign `t+(I-M)v0`. Both are proven, so there is no ambiguity.
- Round-33 null control has `t_g=(M_g-I)v0`, `v0=(1,2)`, giving `t_A=(-1,-1)`, `t_C=(4,0)`, common fixed point `-v0=(p-1,p-2) mod p` (mod 5: `(4,3)`). The algebraic reason the gauge-covariant null gap is exactly zero is `coboundary_eq_conj_right` + `coboundary_mul`: every branch `(M_w,t_w)` is conjugate by the same translation `(I,v0)` to `(M_w,0)`. The literal fixed-`ξ` scalar twist is not a coboundary of this form (Round-33 erratum).
- `MB = [[2,1],[1,0]]` has determinant `-1` (`MB_det`), so it does not belong to `SL₂(ℤ)`; using `B` in the affine group requires `GL₂(ℤ) ⋉ ℤ²`, consistent with `ERRATA.md`.
- Honest scope: finite-dimensional affine group algebra only; the transfer operator, spectrum, and numerical Round-33 gaps are not formalized in Lean.

## 5. Integration and repository hygiene

- `BerggrenZeta.lean` imports `BerggrenZeta.BrandtHeckeCommutativity` and `BerggrenZeta.Gegenbauer24DTower`, with a Round-34 docstring section.
- `Prove2meBridge/NewmathLinks.lean` imports `Prove2meBridge.AffineCoboundaryInvariance` and re-exports `affine_mul_assoc`, `affine_one_mul`, `affine_mul_one`, `affine_mul_inv`, `affine_inv_mul`, `affine_conj_left_translation`, `affine_conj_right_translation`, `affine_coboundary_mul`, `affine_coboundary_fixed_point`, `affine_coboundary_eq_conj_right`, `affine_conj_right_mod_p`.
- Both READMEs document the new modules and declarations.
- Forbidden-token scan over the three new files:
  `grep -nE "sorry|admit|native_decide|^axiom |[^a-zA-Z]axiom " ...` returned **no matches** (exit 1). No new `axiom` was introduced.
- Project module counts after the additions: `berggren-zeta` has 24 files in `BerggrenZeta/`, `prove2me-bridge` has 13 files in `Prove2meBridge/`.

## 6. Build and axiom audit (exact commands, exit codes)

```bash
cd ~/newmath/lean/berggren-zeta
lake build
# Build completed successfully (8051 jobs).
# EXIT:0  (saved in round34/output_round34_lean_track1_berggren_build.txt)
lake env lean scripts/check_axioms.lean
# 283 declarations checked; EXIT:0
# (saved in round34/output_round34_lean_track1_berggren_axioms.txt)

cd ~/newmath/lean/prove2me-bridge
lake build
# Build completed successfully (8732 jobs).
# EXIT:0  (saved in round34/output_round34_lean_track1_bridge_build.txt)
lake env lean scripts/check_axioms.lean
# 158 declarations checked; EXIT:0
# (saved in round34/output_round34_lean_track1_bridge_axioms.txt)
```

Axiom-set summary from the saved logs:
- `berggren-zeta` (283 declarations): only `[propext]`, `[propext, Quot.sound]`, and `[propext, Classical.choice, Quot.sound]`.
- `prove2me-bridge` (158 declarations): all `[propext, Classical.choice, Quot.sound]`.
- No `sorryAx` or nonstandard axiom appears in either log. Representative new lines:

```text
'BerggrenZeta.BrandtHeckeCommutativity.pairwise_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.BrandtHeckeCommutativity.repCount_Q0_5' depends on axioms: [propext]
'BerggrenZeta.BrandtHeckeCommutativity.repCount_Q1_5' depends on axioms: [propext]
'BerggrenZeta.BrandtHeckeCommutativity.common_eisenstein_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.BrandtHeckeCommutativity.common_cusp_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.BrandtHeckeCommutativity.ramanujan_petersson_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.Gegenbauer24DTower.cD_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.Gegenbauer24DTower.laplacianPoly_Zpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.Gegenbauer24DTower.laplacianPoly_Zpoly24' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.Gegenbauer24DTower.laplacianPoly_P2_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'BerggrenZeta.Gegenbauer24DTower.cD_eight_eq_c' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.conj_left_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.conj_right_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.coboundary_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.coboundary_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'AffineCoboundaryInvariance.null_control_fixed_point_MA_mod5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NewmathBridge.affine_conj_right_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Build warnings are pre-existing project linter warnings in `Prove2meBridge/FractionalTorusHeatTrace.lean`, `Definitions/*.lean`, and `Prove2meBridge/NewmathLinks.lean:88`; the new modules produce no warnings. Two non-failing Lean info suggestions are emitted: pre-existing `BerggrenZeta/FiniteProduct.lean:117` and `AffineCoboundaryInvariance.lean:229` (`Try this: [apply] abel_nf`); neither affects the build or axioms.

## 7. Honest limitations and directive corrections (summary)

1. **Brandt matrices:** exact level-11 matrices are `B(2)=[[1,2],[3,0]]`, `B(3)=[[2,2],[3,1]]`, `B(5)=[[4,2],[3,3]]`; the directive's `[[1,2],[2,1]]` guess for `B(2)` is wrong. Traces are `1, 3, 7` and determinants `-6, -4, 6`, equal to `p+1+a_p` and `(p+1)a_p` with `(a_2,a_3,a_5)=(-2,-1,1)`. Right Eisenstein/cusp eigenvectors are `(1,1)` and `(2,-3)`; left/theta-coefficient eigenvectors are `(3,2)` and `(1,-1)`.
2. **Gegenbauer coefficients:** the parameter is `λ=(d-2)/2`, and the exact coefficient is `(-1)^m (λ)_{k-m} 2^{k-2m}/(m!(k-2m)!)`; the directive's recurrence with `d-4` is exact, and at `d=8` it reduces to the existing `2k-2m+4` recurrence. `cD 8 = E8HarmonicTower.c` is formally proved (`cD_eight_eq_c`).
3. **Affine conjugation:** the formula `t+(M-I)v0` is right conjugation `(I,v0)⁻¹(M,t)(I,v0)`; left conjugation is `t+(I-M)v0`. Both signs are formally proved.
4. **Finite scope:** all three modules prove exact finite algebraic statements. No analytic Hecke theory, theta modularity, Leech construction, transfer-operator spectrum, or zeta residues are formalized; these are stated as explicit scope limits in the module docstrings.
