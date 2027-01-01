# `berggren-zeta` — Lean 4 formalization

Toolchain: `leanprover/lean4:v4.28.0` (Mathlib via path dependency on
`/home/raver1975/lean/Catalog/.lake/packages/mathlib`, rev v4.28.0).

## Main theorem

`BerggrenZeta.berggren_closed_form` (`BerggrenZeta/ClosedForm.lean`):

```lean
theorem berggren_closed_form {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, f s n) =
      riemannZeta s * LSeries (fun n : ℕ => chi4 (n : ZMod 4)) s /
        ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s))
```

where `f s n = g n * n^(-s)` and `g n = 2^(ω(n))` if every prime factor of `n` is
`≡ 1 (mod 4)` (and `n ≠ 0`), else `0`.  This is `T(s) = 2 Z(s) + 1` where `Z` is the
Berggren-tree zeta function.

Verified: `#print axioms BerggrenZeta.berggren_closed_form` reports only
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

## Build

```bash
cd ~/newmath/lean/berggren-zeta
lake build
```

## Files

- `BerggrenZeta/Defs.lean` — `chi4`, `admissible`, `g`, multiplicativity `g_mul_of_coprime`,
  prime-power values `g_prime_pow`.
- `BerggrenZeta/Summability.lean` — `σ₀(n)` comparison, `summable_norm_g_mul`
  (absolute convergence for `Re s > 1`).
- `BerggrenZeta/EulerProduct.lean` — `f`, `eulerProduct_f`, local factors:
  `local_two = 1`, `local_one_mod_four = (1+x)/(1-x)`, `local_three_mod_four = 1`.
- `BerggrenZeta/FiniteProduct.lean` — finite-product identity for any finite prime set
  containing `2` (`finite_product_identity`).
- `BerggrenZeta/ClosedForm.lean` — limits via Mathlib's Euler products for `ζ(s)`,
  `L(s,χ₄)` and `ζ(2s)`; main theorem `berggren_closed_form`.
- `BerggrenZeta/TreeZeta.lean` — `Zarith s = (T(s) − 1)/2` and `Zarith_closed_form`
  (the same identity in tree-zeta shape).

## What is not formalized yet

- the combinatorial bijection between the Berggren tree nodes and the admissible
  coefficients `g` (i.e. `Z(s) = (T(s) - 1)/2` with `Z(s) = Σ_{words} c(w)^{-s}`);
  the six sorry-free files in `~/lean/Catalog/Computation/BerggrenZeta*.lean` give the
  tree side;
- legs, twists, the class-group theorem, the area/Witten B₂ identity;
- continuation to `Re s > 1/2` and the residue `1/(2π)`.

## Round 11 addition: oriented spectral zeta quotient

`BerggrenZeta/OrientedArea.lean` records the algebraic identity behind the
round-10 catalog claim linking the primitive Pythagorean-area denominator to
the catalog's oriented-double spectral zeta `spectralZetaC s = ζ(s)^2 (1-2^{-s})`:

- `spectralZetaC_four_mul_zeta_two`: `SC(4s) · ζ(2s)^2 = SC(2s) · ζ(4s)^2 · (1 + 2^{-2s})`
  (the common factor `1 - 2^{-2s}` cancels);
- `areaZeta_eq_spectralZeta`: on the non-vanishing domain,
  `A(s) / ((1+2^{-2s}) ζ(4s)) = A(s) SC(2s) ζ(4s) / (ζ(2s)^2 SC(4s))`;
- `one_add_two_cpow_quarterPeriod`: at `s = -(2m+1) · (2πi/log2)/4`,
  the factor `1 + 2^{-2s}` vanishes.

This file is self-contained (mathlib only) because the old catalog
`NumberTheory/SpectralZeta.lean` still imports the stale `Catalog.` module prefix.
It is imported by `BerggrenZeta.lean` and built by `lake build`.

## Round 25 addition: exact boundary correction and Perron kernel

`BerggrenZeta/BoundaryCorrection.lean` formalizes the finite D₄-orbit partition
behind `Z_prim(s) = 4 + 4·2^{-s} + 8(1+2^{-s})Z_T(s)` at the level of norm
coefficients.  It defines the axis, diagonal, opposite-parity interior and odd-odd
interior parts of `primSet N`, proves the disjoint union decomposition, the orbit
cardinality `8`, the bijection `(m,n) ↦ (m+ni)/(1+i)` between odd-odd interior
points of norm `2M` and opposite-parity interior points of norm `M`, and the exact
coefficient identity

`primCoeff N = (if N=1 then 4 else 0) + (if N=2 then 4 else 0) + 8 treeCoeff N + 8 (scaleTwo treeCoeff) N`.

The function-level formal Dirichlet-series version is
`boundary_partition_formal_dirichlet`.  No analytic convergence or
`∑'` manipulation is formalized; `ζ_T` here is the coefficient series indexed by
primitive pairs `0 < n < m` (`treeCoeff`), so the bijection from Euclid pairs to
Pythagorean triples is not re-proved.

`BerggrenZeta/PerronKernel.lean` proves the exact algebraic identity
`perron_pole_leakage` for the real part of the Perron pole term
`π X^{1/2+it}/(1/2+it)` and the bound `perron_pole_leakage_bound`, with
`|((1/2)cos θ + t sin θ)/(1/4+t²)| ≤ 4/(1+|t|)`
(`perron_kernel_abs_le`).  The Perron formula itself, `Res_{s=1} Z_{Z[i]} = π`
(requiring `L(1,χ_{-4}) = π/4`), zero resonances, and Mellin smoothing are not
formalized.

Axiom audit:

```bash
lake env lean scripts/check_axioms.lean
```

## Round 26 addition: parabolic submonoid convergence and D=5 finite-group audit

`BerggrenZeta/ParabolicSubmonoid.lean` formalizes the exact seed action
`M_A = [[2,-1],[1,0]]`, `M_C = [[1,2],[0,1]]` (with the 3x3 Berggren matrices
recorded for reference), the pair state `(m_w,n_w) = M_w(2,1)` and height
`c(w) = m_w^2 + n_w^2` (as a real-valued `height`).  It proves the parabolic
submonoid Dirichlet convergence theorem

```lean
theorem BerggrenZeta.Parabolic.parabolic_height_summable :
  Summable (fun w : List Bool => (height w) ^ (-(19/20 : ℝ)))
```

with explicit rational exponent `σ₀ = 19/20 < 1` (Round 27 improvement; the
Round-26 `49/50` statement is retained as
`parabolic_height_summable_49_50`).  The proof decomposes words
into `A`/`C` runs, proves exact run-height inequalities, bounds the total
`A`- and `C`-run weights by rational numbers (`∑ wA ≤ 5/4`, `∑ wC ≤ 3/4`,
using dyadic Cauchy condensation and a `norm_num` block table over depths
`1..1023`), and injects words into a summable two-state/paired code space.
All main declarations depend only on `[propext, Classical.choice, Quot.sound]`.
The improved Round-27 constants are `∑ wA ≤ 13/10`, `∑ wC ≤ 153/200`, with
product `≤ 199/200 < 1`; see the Round 27 section below.

`BerggrenZeta/TwinForestD5.lean` does **not** formalize the false "two
geometric forests" statement.  It records the correct finite-group Fourier
identity `T₁ − T_g = ∑ wt · χ_g` for the two ideal classes `G = ZMod 2` of
`Z[√-5]`, the totalization `T₁ + T_g = S`, and the split-prime formal local
coefficient identity `local_factor_identity` for `(1-X²)/(1-aX)²` with
`a² = 1`.  Analytic Euler-product convergence and the genus Hecke L-function
identification remain classical analytic inputs and are not formalized.


## Round 27 addition: improved parabolic bound and `D = -23` coefficient model

`BerggrenZeta/ParabolicSubmonoid.lean` now proves the improved explicit bound

```lean
theorem BerggrenZeta.Parabolic.parabolic_height_summable :
  Summable (fun w : List Bool => (height w) ^ (-(19/20 : ℝ)))
```

using the same exact run-length majorant with a 51-block rational head certificate
over depths `1..1023`, tail cutoff `1024`, and dyadic ratio `q = 27/50`.  The
Round-26 `49/50` theorem is kept as `parabolic_height_summable_49_50`.  The false
plan bracket `0.68 < δ < 0.72` is **not** formalized; the theorem is only an
upper bound `δ ≤ 19/20`, not the true value `δ ≈ 0.82895`, and no lower bound or
analytic continuation is claimed.

`BerggrenZeta/CubicForestD23.lean` formalizes the finite/algebraic part of the
`D = -23` class-character story:

- `Q1`, `Q2`, `Q3` and the reflection symmetry `Q2 x y = Q3 x (-y)`;
- representation-count functions `repCount` / `primRepCount` and the bijections
  proving `repCount_Q2_eq_Q3` and `primRepCount_Q2_eq_Q3`;
- coefficient-level identities `formalZ_Q2_eq_Q3`,
  `signedCoeff_eq_two_lCoeff` and `signedCoeff_eq_two_classCharacter`;
- finite `C_3` character orthogonality (`chi3_sum_zero`, `chi3_sq_sum_zero`,
  `chi3_cube`) and the character-combination identity
  `characterCombination_eq_signed`.

The analytic statements (infinite Epstein series convergence, residue
`2π/√23`, identification with the `S_3` Artin `L`-function of
`η(τ)η(23τ)`, and the primitive `1/ζ(2s)` factor) remain outside Lean and are
documented as an analytic gap in the module docstring.  No `sorry`, `admit`,
`native_decide`, or new `axiom` is used in either Round-27 file; all checked
declarations depend only on standard axioms (`[propext, Classical.choice,
Quot.sound]`, with `Q2_eq_Q3_neg_y` using only `[propext, Quot.sound]`).

## Round 28 Track 2 addition: `D = -47` dihedral class model and E8 zonal harmonic

`BerggrenZeta/DihedralForestD47.lean` formalizes the finite/algebraic `D = -47`
`C_5`-class-character story:

- reduced forms `Q1 = [1,1,12]`, `Q2± = [2,±1,6]`, `Q3± = [3,±1,4]`, all
  discriminant `-47`, and reflection symmetries `Q2⁺(x,y) = Q2⁻(x,-y)`,
  `Q3⁺(x,y) = Q3⁻(x,-y)`;
- representation-count and primitive-count bijections
  `repCount_Q2p_eq_Q2m`, `repCount_Q3p_eq_Q3m`, their primitive versions, and
  formal coefficient equalities `formalZ_Q2p_eq_Q2m`, `formalZ_Q3p_eq_Q3m`;
- golden-ratio pole cancellation `phi_pole_residue_cancellation :
  1 + (phi - 1) - phi = 0`, conjugate `goldenConj_eq_one_sub_goldenRatio`,
  real weights `weight1`, `weight2` with `weight_sum_zero_at_phi` and
  `L1Combination_diagonal_zero`, plus the conjugate `L2Combination`;
- finite `C_5` character algebra: `chi5_sum_zero`, `chi5_sq_sum_zero`,
  `chi5_pow_five`, pair-sum quadratics `pair_sum_quadratic` /
  `pair_sum2_quadratic`, and `symmetricCharacterCombination_diagonal_zero`.

Only the finite coefficient/character algebra is formalized.  Analytic
Epstein series convergence, residues `2π/√47`, the identification with the
two embeddings of LMFDB orbit `47.1.b.a`, primitive `1/ζ(2s)`, and entireness
remain outside Lean and are stated as an analytic gap in the module docstring.

`BerggrenZeta/E8HarmonicDelta.lean` uses the **corrected** degree-8
Gegenbauer polynomial

`C8(t) = 11520 t^8 - 16128 t^6 + 6720 t^4 - 840 t^2 + 15`

(note: the `1/2(3003 t^8 - 5460 t^6 + 3150 t^4 - 588 t^2 + 21)` formula in
some Round-28 drafts is not `C_8^{(3)}` and fails harmonicity).  It proves:

- `zonal8_eq_C8` and the genuine Mathlib Fréchet-Laplacian theorem
  `zonal8_harmonic`: for `‖u‖ = 1`, `Laplacian.laplacian (zonal8 u) = 0` on
  `EuclideanSpace ℝ (Fin 8)`;
- conditional on `E8RootShell R v` (240 roots, exact inner-product
  multiplicities `(126,56,56,1,1)` at values `(0,1,-1,2,-2)`), the root-power
  sum `P8RootSum R v = 144` (`P8RootSum_eq_144`) and nonvanishing
  `e8_root_shell_P8_ne_zero`;
- the zonal shell sum `P8ZonalShell R v = 103680` (`P8ZonalShell_eq_103680`).

The explicit 240-root E8 set, its distribution proof, the power-sum invariant
equivalence, weighted-theta modularity and the `34560 Δ` identity are not
formalized here.  All Round-28 declarations depend only on standard axioms
`[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide`, or new `axiom` occurs in the new modules.

## Round 29 Track 1 addition: induced jump maps and general-`k` E8 harmonic tower

`BerggrenZeta/InducedJumpMap.lean` formalizes the induced parabolic jump maps:

- `MA = [[2,-1],[1,0]]`, `MC = [[1,2],[0,1]]`, `NA = MA - 1`,
  `NC = MC - 1` (`NA_eq_sub_one`, `NC_eq_sub_one`), nilpotence
  `NA_sq : NA * NA = 0`, `NC_sq : NC * NC = 0`;
- the induction formulas `MA_pow : MA ^ k = 1 + (k : ℤ) • NA`,
  `MC_pow : MC ^ k = 1 + (k : ℤ) • NC` and explicit entries
  `MA_pow_explicit : MA ^ k = [[k+1,-k],[k,1-k]]`,
  `MC_pow_explicit : MC ^ k = [[1,2k],[0,1]]`;
- entrywise `p`-periodicity `MA_pow_modEq`, `MC_pow_modEq`:
  `(M ^ p) i j ≡ (1 : M2) i j [ZMOD (p : ℤ)]` for every `p : ℕ`
  (for `p = 0`, `Int.ModEq _ _ 0` is equality and `M^0 = 1`, so the
  statement holds uniformly);
- `gA k x = 1 - (1-x)/(1+k(1-x))`, `gC k x = x/(1+2kx)`, with exact derivatives
  `hasDerivAt_gA : gA' = (1+k(1-x))^{-2}`, `hasDerivAt_gC : gC' = (1+2kx)^{-2}`
  (and `deriv_gA_Icc`, `deriv_gC_Icc` on `[0,1]` for every `k : ℕ`);
- uniform hyperbolicity for `k ≥ 1`: on `[0,1/3]`,
  `deriv_gA_le : deriv (gA k) x ≤ 9/25` and `gA_mem_Icc : gA k x ∈ [1/2,1]`;
  on `[1/2,1]`, `deriv_gC_le : deriv (gC k) y ≤ 1/4` and
  `gC_mem_Icc : gC k y ∈ [0,1/3]`.  The bounds are sharp at `k = 1`
  (`deriv_gA_one_sharp`, `deriv_gC_one_sharp`).  All endpoint inequalities are
  true as stated; no correction was needed.

`BerggrenZeta/E8HarmonicTower.lean` formalizes the general-degree zonal tower:

- Gegenbauer coefficients `c k m = (-1)^m (k-m+2)!/(2 m!(k-2m)!) 2^{k-2m}`
  and the exact recurrence `c_recurrence`, plus the directive form
  `c_recurrence_directive` with `2(m+1)(2k-2m+4)`;
- the zonal polynomial `Z k u v = ∑_{m=0}^{⌊k/2⌋} c k m (u·v)^{k-2m} ‖v‖^{2m}`
  and its polynomial lift `Zpoly k u : MvPolynomial (Fin 8) ℝ`, with
  `eval_Zpoly`;
- the formal 8D Laplacian `laplacianPoly P = ∑ i, pderiv i (pderiv i P)` and
  the main theorem
  `laplacianPoly_Zpoly : laplacianPoly (Zpoly k u) = 0` for every `k : ℕ` and
  every unit `u` (`∑ i, u i ^ 2 = 1`), with pointwise corollary
  `eval_laplacianPoly_Zpoly`;
- the concrete degree-12 witness `C12` with `C12_eq_sum` (exact coefficients
  from `c 12 m`), `C12_zero = 28`, `C12_half = 5`, `C12_one = 6188`,
  `P12_root_value : 2^6 * C12 1 = 396032`, and, conditional on
  `E8HarmonicDelta.E8RootShell R v` (multiplicities
  `0:126, 1:56, -1:56, 2:1, -2:1`; grouped `(126, 112, 2)`),
  `shellSum12_eq : shellSum12 R v = 1053696` and
  `e8_shell_P12_ne_zero : shellSum12 R v ≠ 0`.

Honest scope: the 240-element E8 root set and its inner-product distribution are
not constructed in Lean; the shell theorems are conditional on the abstract
`E8RootShell` of `E8HarmonicDelta`.  Weighted theta modularity, shell
enumeration, and the `E4Δ`/`E6Δ`/`E4E6Δ` identifications remain outside this
finite module.  All Round-29 declarations depend only on
`[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide`, or new `axiom` occurs in either new module.

## Round 30 Track 1 addition: finite `D = -71` dihedral class model

`BerggrenZeta/DihedralForestD71.lean` formalizes the finite/algebraic `D = -71`
`C_7`-class-character story:

- reduced forms `Q1 = [1,1,18]`, `Q2± = [2,±1,9]`, `Q3± = [3,±1,6]`,
  `Q4± = [4,±3,5]`, all of discriminant `-71`, and reflection symmetries
  `Q2+/Q2-`, `Q3+/Q3-`, `Q4+/Q4-` via `(x,y) ↦ (x,-y)`;
- representation-count and primitive-count bijections
  `repCount_Q2p_eq_Q2m`, `repCount_Q3p_eq_Q3m`, `repCount_Q4p_eq_Q4m`, their
  primitive versions, and formal coefficient equalities
  `formalZ_Q2p_eq_Q2m`, `formalZ_Q3p_eq_Q3m`, `formalZ_Q4p_eq_Q4m` (and
  primitive versions);
- the primitive seventh root of unity `zeta7 = exp(2πi/7)` with
  `zeta7_isPrimitiveRoot`, `zeta7_pow_sum_zero`, `cos_sum_zero`, and the exact
  heptagonal pole-residue cancellation
  `heptagonal_cancellation_1`, `heptagonal_cancellation_2`,
  `heptagonal_cancellation_3`,
  `heptagonal_cancellation_all :
  1 + 2 cos(2πj/7) + 2 cos(4πj/7) + 2 cos(6πj/7) = 0` for `j ∈ {1,2,3}`,
  together with `heptagonalCombination` and
  `heptagonalCombination_diagonal_zero`;
- finite `C_7` character algebra: `chi7`, `seventh_root_pow_seven`,
  `chi7_sum_zero`, `chi7_sq_sum_zero`, `chi7_pow_seven`,
  `symmetricCharacterCombination_eq_pair_sums`, `pair_sums_add`,
  `chi7_coefficients_sum_zero`, and
  `symmetricCharacterCombination_diagonal_zero`.

Only the finite coefficient/character algebra is formalized.  Analytic
Epstein series convergence, the common residue `2π/√71`, the identification
with the three embeddings of LMFDB orbit `71.1.b.a` (dimension 3 over
`3.3.49.1`), the primitive `1/ζ(2s)` factor, and entireness remain outside
Lean and are stated as an analytic gap in the module docstring.  All Round-30
declarations depend only on `[propext, Classical.choice, Quot.sound]`; no
`sorry`, `admit`, `native_decide`, or new `axiom` occurs in the new module.

## Round 31 Track 2 addition: quaternion norm forms `Q0`, `Q1` for `B_{11,∞}`

`BerggrenZeta/QuaternionX011.lean` formalizes the finite/exact part of the
Round-30 `H4B` calculation for the definite quaternion algebra
`B = (-1,-11)` ramified at `{11, ∞}` (maximal order class number 2):

- Explicit integral quaternary forms
  `Q0 x1 x2 x3 x4 = x1²+x2²+3x3²+3x4²+x1x3+x2x4` and
  `Q1 x1 x2 x3 x4 = 2x1²+4x2²+3x3²+2x4²+4x1x2+2x1x3+x1x4+5x2x3+3x2x4+2x3x4`,
  with real versions `Q0R`, `Q1R`.
- Exact sum-of-squares completions:
  `four_mul_Q0 : 4 Q0 = (2x1+x3)² + (2x2+x4)² + 11x3² + 11x4²`,
  `eight_mul_Q1 : 8 Q1 = (4x1+4x2+2x3+x4)² + (4x2+3x3+2x4)² + 11x3² + 11x4²`.
  Positive definiteness follows: `Q0_nonneg`, `Q1_nonneg`, `Q0_eq_zero_iff`,
  `Q1_eq_zero_iff`, `Q0_pos_of_ne_zero`, `Q1_pos_of_ne_zero`, and the real
  versions `Q0R_pos`, `Q1R_pos`.
- Exact representation counts in `{-2,-1,0,1,2}^4`, which contains all integer
  representations for `n ≤ 4` by `Q0_coord_bounds_of_le_four` and
  `Q1_coord_bounds_of_le_four` (the latter using the Schur-complement
  certificate `eleven_mul_Q1_le : 11 x1² ≤ 12 Q1`, proved from
  `92 (12 Q1 - 11 x1²) = 69A² + 3B² + 44C²`):
  * `repCount_Q0_1..4 : r_Q0(1..4) = 4, 4, 8, 20`;
  * `repCount_Q1_1..4 : r_Q1(1..4) = 0, 12, 12, 12`.
- Normalized difference and `f11 = η²η(11)²`: `thetaDiff_values` gives
  `r_Q0 - r_Q1 = (4,-8,-4,8)`, `normalizedDiff_values` gives
  `(r_Q0 - r_Q1)/4 = (1,-2,-1,2)`, and `normalizedDiff_eq_f11Leading` matches
  `f11Leading` (the first four `f11` coefficients `q - 2q² - q³ + 2q⁴`).
- Formal common-Eisenstein/class-residue cancellation:
  `common_eisenstein_cancellation`: `(E n + (8/5) f n) - (E n - (12/5) f n) = 4 f n`;
  `classChar2`, `classChar2_sum_zero`, `classResidue`, `classResidue_zero`, and
  `shared_pole_residue_cancellation : 1*R + (-1)*R = 0`.

Honest scope: the analytic/modular statements are not formalized — no proof of
theta-series modularity, of the Eisenstein decomposition
`Θ_Q0 = E_2^(11) + (8/5) f11`, `Θ_Q1 = E_2^(11) - (12/5) f11`, of
`Θ_Q0 - Θ_Q1 = 4 f11` for all `n`, or of a pole residue at `s = 1`. The
common-term lemma is purely algebraic. `BerggrenZeta.lean` imports the module,
and `scripts/check_axioms.lean` prints the axioms of all main declarations
(standard axioms only, no `sorry`/`admit`/`native_decide`).

## Round 32 Track 2 additions: `QuaternionX014` and `SymplecticHermiteLadder`

`BerggrenZeta/QuaternionX014.lean` formalizes the finite/exact part of the
level-14 Eichler-order calculation (`B = (-1,-1)`, `O_14` of level 7,
reduced discriminant 14):

- Explicit integral quaternary norm forms (LLL-reduced representatives from
  `experiments/output_round31_gkp_lossy.txt`):
  `Q0 x1 x2 x3 x4 = x1²+x2²+5x3²+5x4²-x1x2+x1x3-x1x4+4x3x4` and
  `Q1 x1 x2 x3 x4 = 2x1²+2x2²+3x3²+3x4²+2x1x2-2x1x3-2x1x4-2x2x3+3x3x4`,
  with real versions `Q0R`, `Q1R`.
- Exact sum-of-squares completions:
  `twelve_mul_Q0 : 12 Q0 = 3(2x1-x2+x3-x4)² + (3x2+x3-x4)² + 14(2x3+x4)² + 42x4²`,
  `twelve_mul_Q1 : 12 Q1 = 6(2x1+x2-x3-x4)² + 2(3x2-x3+x4)² + 7(2x3+x4)² + 21x4²`.
  Consequences: `Q0_nonneg`, `Q1_nonneg`, `Q0R_nonneg`, `Q1R_nonneg`,
  `Q0_eq_zero_iff`, `Q1_eq_zero_iff`, `Q0R_pos`, `Q1R_pos`,
  `Q0_pos_of_ne_zero`, `Q1_pos_of_ne_zero`.
- Schur-complement certificates
  `seven_mul_x1_sq_le_twelve_mul_Q0 : 7 x1² ≤ 12 Q0` and
  `seven_mul_x1_sq_le_six_mul_Q1 : 7 x1² ≤ 6 Q1`, and completeness lemmas
  `Q0_coord_bounds_of_le_four`, `Q1_coord_bounds_of_le_four` for the box
  `{-2,-1,0,1,2}^4`.
- Exact representation counts at `n = 1,2,3,4`:
  * `repCount_Q0_1..4 : r_Q0(1..4) = (6, 0, 6, 6)`;
  * `repCount_Q1_1..4 : r_Q1(1..4) = (0, 6, 18, 0)`.
- Exact theta difference and normalization:
  * `thetaDiff_values : (thetaDiff 1, thetaDiff 2, thetaDiff 3, thetaDiff 4) =
    (6, -6, -12, 6)`, and `thetaDiff_eq_six_mul_f14Leading` identifies the
    exact constant `6` (`Θ(Q0) - Θ(Q1) = 6 f14`);
  * `normalizedDiff n = (r_Q0(n) - r_Q1(n)) / 6`,
    `normalizedDiff_values : (1, -1, -2, 1)`, matching
    `f14(τ) = η(τ)η(2τ)η(7τ)η(14τ) = q - q² - 2q³ + q⁴ + ...` via
    `normalizedDiff_eq_f14Leading`.
- Formal common-Eisenstein and `C_2` residue cancellation:
  `common_eisenstein_cancellation : (E n + 3 f n) - (E n - 3 f n) = 6 f n`,
  `classChar2`, `classChar2_sum_zero`, `classResidue`, `classResidue_zero`,
  `shared_pole_residue_cancellation : 1*R + (-1)*R = 0`.
- Honest scope: only finite algebra and finite enumeration are proved; no
  modularity, no all-`n` identity `Θ(Q0)-Θ(Q1)=6 f14`, no analytic Eisenstein
  decomposition or residue at `s = 1`.

`BerggrenZeta/SymplecticHermiteLadder.lean` formalizes the exact GKP Hermite
ladder:

- `hermite_ladder_inequalities : 1 < 2/√3 ∧ 2/√3 < √2 ∧ √2 < 2 ∧ 2 < 4`
  (individual lemmas `one_lt_two_div_sqrt_three`,
  `two_div_sqrt_three_lt_sqrt_two`, `sqrt_two_lt_two`).
- Explicit Gram matrices `gramZ2`, `gramA2`, `gramD4` (D₄ Cartan) and `gramE8`
  (E₈ Cartan for the Bourbaki simple roots of `NewmathLinks.lean`), with
  `det_gramZ2 : det = 1`, `det_gramA2 : det = 3`, `det_gramD4 : det = 4`;
  the 8×8 E₈ determinant `1` is encoded in `e8Data` (not evaluated by the
  kernel).
- Exact minimal norm-squared certificates:
  `Z2_minNormSq : min = 1`, `A2_minNormSq : min = 2`,
  `D4_minNormSq : min = 2`, `E8_minNormSq : min = 2`, each with a
  lower-bound proof for all nonzero vectors in `ℤ^d` and an attaining vector.
  Positivity uses `twelve_mul_normSq_D4` and the Bourbaki-root identity
  `four_mul_normSq_E8`.
- Hermite invariants `LatticeData.hermite L =
  L.minNormSq / L.detGram^(1/L.rank)`:
  `z2_hermite : 1`, `a2_hermite : 2/√3`, `d4_hermite : √2`,
  `e8_hermite : 2`, `leech_hermite : 4`; bundled in `hermite_ladder_values` and
  `hermite_ladder_strict`.  Covolume values
  `covolume L = √L.detGram`: `z2_covolume = 1`, `a2_covolume = √3`,
  `d4_covolume = 2`, `e8_covolume = 1`, `leech_covolume = 1`.
- Data certificates `z2Data_certified`, `a2Data_certified`,
  `d4Data_certified`, `e8Data_certified`, `leechData_certified`.
- Honest scope: the E₈ determinant and all Leech-lattice data are encoded
  cited invariants; the 24-dimensional Leech lattice is not constructed.
  Links to `E8HarmonicDelta.lean` and to `FractionalTorusHeatTraceShortest.lean`
  / `NewmathLinks.E8Lattice` in the separate `prove2me-bridge` project are
  documented in the module docstring.

## Round 33 Track 2 additions: `QuaternionX015` and `QuaternionNormBounds`

`BerggrenZeta/QuaternionX015.lean` formalizes the finite/exact part of the
level-15 Eichler-order calculation (`B = (-1,-3)` ramified at `{3, ∞}`,
`O_15` of level `5`, reduced discriminant `15`, class number `2`):

- Exact LLL-reduced integral quaternary forms from
  `experiments/output_round31_gkp_lossy.txt` lines 303–320:
  * `Q15_0 = Q0 x1 x2 x3 x4 := x1² + x2² + 4x3² + 4x4² + x1*x4 - x2*x3`
    (principal class);
  * `Q15_1 = Q1 x1 x2 x3 x4 := 2x1² + 2x2² + 2x3² + 2x4² - x1*x2 + x3*x4`
    (nonprincipal class).
  Real versions `Q0R`, `Q1R` have the same formulas over `ℝ`.
- Exact sum-of-squares completions:
  * `four_mul_Q0 : 4 Q0 = (2x1+x4)² + (2x2-x3)² + 15x3² + 15x4²`;
  * `eight_mul_Q1 : 8 Q1 = (4x1-x2)² + 15x2² + (4x3+x4)² + 15x4²`.
  Positive definiteness follows: `Q0_nonneg`, `Q1_nonneg`, `Q0R_nonneg`,
  `Q1R_nonneg`, `Q0_eq_zero_iff`, `Q1_eq_zero_iff`, `Q0R_pos`, `Q1R_pos`,
  `Q0_pos_of_ne_zero`, `Q1_pos_of_ne_zero`.
- Completeness of the box `{-2,-1,0,1,2}^4` for `n ≤ 4`:
  `Q0_coord_bounds_of_le_four`, `Q1_coord_bounds_of_le_four`; exact counts
  in that box:
  * `repCount_Q0_1..4 : r_Q0(1..4) = 4, 4, 0, 12`;
  * `repCount_Q1_1..4 : r_Q1(1..4) = 0, 8, 4, 16`.
- Difference and `f15 = η(τ)η(3τ)η(5τ)η(15τ)`:
  * `thetaDiff_values : (r_Q0 - r_Q1)(1..4) = (4,-4,-4,-4)`;
  * `thetaDiff_eq_four_mul_f15Leading` with `f15Leading = (1,-1,-1,-1,0,...)`;
  * `normalizedDiff_values : ((r_Q0 - r_Q1)/4)(1..4) = (1,-1,-1,-1)`;
  * `normalizedDiff_eq_f15Leading`.
- Formal common-Eisenstein / `C_2` residue cancellation:
  `common_eisenstein_cancellation : (E n + 2 f n) - (E n - 2 f n) = 4 f n`,
  `classChar2`, `classChar2_sum_zero`, `classResidue`, `classResidue_zero`,
  `shared_pole_residue_cancellation : 1*R + (-1)*R = 0`.

Honest scope: analytic modularity, the all-`n` identity
`Θ(Q15_0) - Θ(Q15_1) = 4 f15`, the Eisenstein decomposition
`Θ(Q15_0) = E15 + 2 f15`, `Θ(Q15_1) = E15 - 2 f15`, and pole residues are
not formalized; only the finite algebra/enumeration is proved.

`BerggrenZeta/QuaternionNormBounds.lean` adds exact integer lattice reduction
and Cauchy–Schwarz bounds:

- `cauchy_schwarz_sq : (dotZ x y)^2 ≤ sqNormZ x * sqNormZ y` for
  `x y : Fin n → ℤ` (via `Finset.sum_mul_sq_le_sq_mul_sq`).
- Symmetric Gram forms `bilin G x y = x ⬝ᵥ (G *ᵥ y)`,
  `qform G x = bilin G x x`, `normSq_eq_qform` (agreement with
  `SymplecticHermiteLadder.normSq`), `bilin_swap`, `qform_add`, `qform_sub`,
  and the reduction-step inequalities:
  * `reduction_step_le : qform G y ≤ 2 * bilin G x y → qform G (x - y) ≤ qform G x`;
  * `qform_subScaled` and `reduction_step_mul_le` for `x - k y`.
  * `gramD4_symmetric`, `gramD4_reduction_step` instantiate these on
    `SymplecticHermiteLadder.gramD4`.
- Integral Gram matrices `gram4Q0`, `gram8Q1` with
  `qform_gram4Q0 : qform gram4Q0 x = 4 * Q15_0 x` and
  `qform_gram8Q1 : qform gram8Q1 x = 8 * Q15_1 x`, symmetry lemmas
  `gram4Q0_symmetric`, `gram8Q1_symmetric`, reduction steps
  `gram4Q0_reduction_step`, `gram8Q1_reduction_step`, and nonnegativity
  `qform_gram4Q0_nonneg`, `qform_gram8Q1_nonneg`.
- Explicit division-free coordinate bounds:
  * `Q15_0_coord_sq_bounds : 15 x1², 15 x2² ≤ 16 Q15_0` and
    `15 x3², 15 x4² ≤ 4 Q15_0`;
  * `Q15_1_coord_sq_bounds : 15 xi² ≤ 8 Q15_1` for all `i`;
  * `Q15_0_coord_sq_le_of_le`, `Q15_1_coord_sq_le_of_le` for arbitrary
    `N` with `Q ≤ N`;
  * `Q15_0_coord_abs_le_of_le_four : |x1|,|x2| ≤ 2, |x3|,|x4| ≤ 1`;
  * `Q15_1_coord_abs_le_of_le_four : |xi| ≤ 1` for all four coordinates;
  * division-free helpers `abs_le_two_of_fifteen_mul_sq_le_sixtyfour`,
    `abs_le_one_of_fifteen_mul_sq_le_thirtytwo`,
    `abs_le_one_of_fifteen_mul_sq_le_sixteen`.

Honest scope / SQIsign relevance: the module proves exact integer norm
reduction and coordinate-box bounds relevant to quaternion-order lattice
arithmetic in isogeny-based cryptography (SQIsign); it does not formalize
SQIsign or any cryptographic security claim. `BerggrenZeta.lean` imports both
modules and `scripts/check_axioms.lean` checks all new declarations.

## Round 34 Track 1 additions: `BrandtHeckeCommutativity` and `Gegenbauer24DTower`

`BerggrenZeta/BrandtHeckeCommutativity.lean` formalizes the Brandt matrices of
the maximal order `O = ⟨1, i, (1+j)/2, (i+k)/2⟩` of `B_{11,∞}` with the two
ideal classes matching `QuaternionX011.lean` (class 0 = principal `Q0`, class 1
= nonprincipal `Q1`):

- `B2 = [[1,2],[3,0]]`, `B3 = [[2,2],[3,1]]`, `B5 = [[4,2],[3,3]]`;
- pairwise commutativity: `B2_mul_B3_eq_B3_mul_B2`,
  `B2_mul_B5_eq_B5_mul_B2`, `B3_mul_B5_eq_B5_mul_B3`, bundled as
  `pairwise_commute`;
- common right eigenvectors: `eisVec = (1,1)` with eigenvalues `3, 4, 6`
  (`common_eisenstein_eigenvector`) and `cuspVec = (2,-3)` with eigenvalues
  `a2 = -2`, `a3 = -1`, `a5 = 1` (`common_cusp_eigenvector`);
  left/theta-coefficient eigenvectors `eisDualVec = (3,2)` and
  `cuspDualVec = (1,-1)` (`common_eisenstein_left_eigenvector`,
  `common_cusp_left_eigenvector`);
- `trace_eq_p_add_one_add_ap`, `det_eq_p_add_one_mul_ap`,
  `ramanujan_petersson_2/3/5/all` (`a_p² ≤ 4p`);
- certified representation counts at `n = 5`: `repCount_Q0_5 = 16`,
  `repCount_Q1_5 = 12`, with box completeness `Q0_coord_bounds_of_eq_five`,
  `Q1_coord_bounds_of_eq_five`; theta vectors `thetaAt1`, `thetaVec2`,
  `thetaVec3`, `thetaVec5` tied to `QuaternionX011.repCount` and
  `B2_mulVec_thetaAt1`, `B3_mulVec_thetaAt1`, `B5_mulVec_thetaAt1`,
  `B2_mulVec_thetaVec2`.

The entries are derived from exact quaternion ideal counting: `B(p)_{i0} =
r_{Q_i}(p)/4` and row sums `p+1`, with direct enumeration of the right ideals
of index `p²` in the two classes confirming the matrices. Honest scope: only
the finite matrix algebra and finite representation counts are formalized; the
analytic Hecke theory and the identification with `f11 = η(τ)²η(11τ)²` remain
classical inputs (the first four coefficients are in `QuaternionX011.lean`).

`BerggrenZeta/Gegenbauer24DTower.lean` generalizes
`BerggrenZeta.E8HarmonicTower` from `ℝ^8` (`λ = 3`) to arbitrary `d ≥ 3` with
`λ = (d-2)/2`:

- rising factorial `rising`, `lambdaD d = (d-2)/2`, and
  `cD d k m = (-1)^m (λ)_{k-m} 2^{k-2m}/(m!(k-2m)!)`;
- exact recurrence `cD_recurrence`:
  `(k-2m)(k-2m-1)c_{k,m} + 2(m+1)(2k-2m+d-4)c_{k,m+1} = 0`;
- `V d = Fin d → ℝ`, `dot`, `normSq`, `Z d k u v`, `dotPoly`, `normSqPoly`,
  `Zpoly d k u`, `eval_Zpoly`, `laplacianPoly d`;
- `laplacianPoly_monomial`: in dimension `d`,
  `Δ_d(s^a r^b) = a(a-1)s^{a-2}r^b + 2b(2a+2b+d-2)s^a r^{b-1}`;
- `laplacianPoly_Zpoly`: for all `d ≥ 3`, all `k : ℕ` and unit `u`,
  `laplacianPoly d (Zpoly d k u) = 0`, with pointwise
  `eval_laplacianPoly_Zpoly`;
- explicit `d = 24` (`λ = 11`, Leech `Λ₂₄`) instantiation: `lambdaD_24 = 11`,
  `c24`, `Z24`, `Zpoly24`, `laplacianPoly24`, `laplacianPoly_Zpoly24`,
  `eval_laplacianPoly_Zpoly24`; degree-2 witness
  `P2_24 u v = 264 (u·v)^2 - 11 ‖v‖²`, `P2_24_eq_Z24`, and its harmonicity
  `laplacianPoly_P2_24`;
- consistency with the existing `d = 8` module: `rising_three` and
  `cD_eight_eq_c : cD 8 k m = E8HarmonicTower.c k m`.

Honest scope: finite polynomial differential algebra only; no analytic Leech
theta-series modularity, no construction of the Leech lattice, and no shell
counts are formalized. All Round-34 declarations depend only on
`[propext, Classical.choice, Quot.sound]` (or a subset); no `sorry`, `admit`,
`native_decide`, or new `axiom` occurs in the new modules.
