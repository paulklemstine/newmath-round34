# Round 34 Master Context & Execution Directive — paulklemstine/newmath

Mission: strict scientific method: falsifiable hypotheses, controlled numerical experiments with explicit null controls, brutal errata auditing (ERRATA.md), zero-sorry Lean 4 formalizations verified under standard axioms only across `lean/berggren-zeta/` and `lean/prove2me-bridge/`.

**Scope (STRICT):** pure mathematics, Lean 4, continuous-variable quantum information, mathematical/condensed-matter wave physics. NO LLM/vector compression or physical/3D-printable acoustic fabrication.

## PART I: CUMULATIVE VERIFIED BASELINE (ROUNDS 1–33)
Inspect Round 31–33 scripts, JSON atlases, reports in experiments/, round32/, round33/, lean projects before new code.

1. **2D tree/Gaussian lattice/Rational Scale Principle:** M_A=[[2,-1],[1,0]]=I+N_A, M_B=[[2,1],[1,0]], M_C=[[1,2],[0,1]]=I+N_C; det +1,+1,−1; N_A²=N_C²=0. Z_{Z[i]}(s)=4ζ(s)L(s,χ_{-4}), Res_{s=1}=π. Z_T(s)=[1/(2(1+2^{−s}))](ζ(s)L(s,χ_{−4})/ζ(2s)−1−2^{−s}). Perron leakage M(t;X)=Re(π X^{1/2+it}/(1/2+it))=O(X^{1/2}/(1+|t|)). Rational Scale Principle H→H^α: Z_{H^α}(s)=Z_H(αs), s0→s0/α.
2. **Pole-cancellation hierarchy:** `NonAbelianTraceCancellation.lean` (arbitrary finite group representation/no invariant vector → average=0 → trace sum R=0; S3 2D irrep); `FiniteAbelianPoleCancellation.lean`; `GenericPoleCancellation.lean`; certified discriminants D=5,23,31,47,71. (Audit known caveats: D=5 class-labelled diff includes local/ζ(2s) factors, not entire; TwinForestD5 finite Z/2 only.)
3. **Dynamics/Weyl/BGS/affine:**
   - IFS g_C=x/(1+2x) on [0,1/3], g_B=1/(2+x) on [1/3,1/2], g_A=1/(2−x) on [1/2,1]. Directive says certified two-sided Lean bracket δ_AC≈0.703<1. [Audit: actual δ_AC=0.8289509287±2e-9; ParabolicSubmonoid.lean proves only upper bound Summable height^{-(19/20)}.]
   - InducedJumpMap: M_A^k=I+kN_A, M_C^k=I+kN_C, p-periodicity, derivatives ≤9/25 and1/4.
   - Round32 phase Weyl: δ_AC=0.828950928653832, δ_AB=0.719498024836644, δ_no_run=0.398073004662983; H1A/H1B falsified (no-run β≈0.826 not δ; BGS gaps shrink).
   - Round33 affine super-approximation on W_no_run: Δ_p^aff for p=5,7,11,13 = 0.105806,0.131129,0.171061,0.172105 (>0, finite p); coboundary null control Δ=0 exact; gauge-covariant block operator needed. H3B falsified: W_AC has cleaner vertical band gap.
   - Selberg lengths: even-B det+1 2 arccosh(|tr|/2); odd-B det−1 2 arcsinh(|tr|/2) (|tr|>2).
4. **Higher-dimensional lattices:**
   - Quaternion trilogy: X011 f11=η²η11²; X014 raw theta diff =6 f14; X015 raw=4 f15; `QuaternionNormBounds.lean`; SQIsign bounds.
   - E8: Z_E8=240ζ(s)ζ(s−3); (1/720)(Z_{E8^3}−Z_Λ24)=L(s,Δ); C8(t)=11520t^8−16128t^6+6720t^4−840t²+15; P8 root value 103680 (theta shell coefficient 24,883,200); Python tower S12/S16/S18/S22/S24 over Q(√144169), S28 over Q(√18209).
   - SymplecticHermiteLadder: γ(Z²)=1<2/√3<√2<2<4 (ordinary Hermite invariants).
   - Round32 soft-syndrome GKP+Steane and genus2 Siegel: weight8 E8²−D16+ theta vanishes; weight10 Θ_{E8²,P}=−80640χ10; weight12 15Θ_D24+−23Θ_E8³+8Θ_Λ24=529920χ12. χ10/χ12 are SK lifts of weight18 E6Δ/weight22 E4E6Δ, NOT Δ; λχ12(T(p))=a_p(E4E6Δ)+p^11+p^10 = 2784,107352 at p=2,3.
   - Round33 Track1 finite-energy MacWilliams LP: 8D radial Laguerre L_k^(3); 20-point grid F_LP≥F_E8; min gap1.0889256e−3 at (.15,.15); primal-dual gap≤2.723e−9.
   - Leech shell n3=16,773,120; 11-design.
5. **High-k scattering & Cavity QED baseline:**
   - Round32 spectral BEM/DtN S-matrix, kL∈[50,300], unitarity max 2.396e-14, pole stability ~7.7e-5, H4A falsified (γ_min .00485–.04886 3ap vs .00366–.03036 single; no PR-gap convergence).
   - Round33 Cavity QED H5A null/falsified: Aubry–André chains L_e=64,128 coupled to top8 modes from round32_semiclassical_poles.json band k_center=300; max shift vs single 5.317% at one point, randomized/uniform nulls ≤1.247%; Hermiticity/Lindblad checks pass.
6. **Lean inventory (34 modules):**
   - `lean/berggren-zeta/BerggrenZeta/` (22): Defs, Summability, FiniteProduct, EulerProduct, ClosedForm, OrientedArea, TreeZeta, BoundaryCorrection, PerronKernel, TwinForestD5, CubicForestD23, ParabolicSubmonoid, DihedralForestD47, DihedralForestD71, E8HarmonicDelta, InducedJumpMap, E8HarmonicTower, QuaternionX011, QuaternionX014, SymplecticHermiteLadder, QuaternionX015, QuaternionNormBounds.
   - `lean/prove2me-bridge/Prove2meBridge/` (12): Basic, BinaryQuadraticForm, BinaryQuadraticFormCard_automorphs, BinaryQuadraticFormExistsUnique_reduced_and_finite, FractionalTorusHeatTrace, FractionalTorusHeatTraceShortest, RationalLargeSieve, GenericPoleCancellation, FiniteAbelianPoleCancellation, NonAbelianTraceCancellation, SiegelGramInvariance, NewmathLinks.

## PART II: ROUND 34 EXECUTION TRACKS (PRIORITY ORDER)

### Track 1 (Priority 1 — Dual-Package Lean 4, 34→37 modules): BrandtHeckeCommutativity.lean, Gegenbauer24DTower.lean, AffineCoboundaryInvariance.lean
Deliverables: `lean/berggren-zeta/BerggrenZeta/BrandtHeckeCommutativity.lean`, `lean/berggren-zeta/BerggrenZeta/Gegenbauer24DTower.lean`, `lean/prove2me-bridge/Prove2meBridge/AffineCoboundaryInvariance.lean`. Update BerggrenZeta.lean, NewmathLinks.lean, both check_axioms.lean.
- **BrandtHeckeCommutativity.lean:** Define explicit 2×2 integer Brandt matrices B(2),B(3),B(5) for level 11 (B_{11,∞}, matching 2 ideal classes in QuaternionX011.lean); formally prove pairwise commutativity B(2)B(3)=B(3)B(2), B(2)B(5)=B(5)B(2), B(3)B(5)=B(5)B(3); certify common Eisenstein eigenvector with eigenvalue p+1 and cusp eigenvector with eigenvalues a_p(f11)∈{−2,−1,+1}; certify Ramanujan–Petersson a_p²≤4p for p∈{2,3,5}.
- **Gegenbauer24DTower.lean:** Generalize E8HarmonicTower.lean (d=8, λ=3) to arbitrary dimension d≥3 (parameterized by λ=(d−2)/2 or integer d): prove zonal Gegenbauer polynomial Z_u^{(k,d)}(v)=Σ_{m=0}^{⌊k/2⌋} c_{k,m}^{(d)}(u·v)^{k−2m}‖v‖^{2m} satisfies ∇²Z=0 in ℝ^d for all k:ℕ via recurrence (k−2m)(k−2m−1)c_{k,m}^{(d)} + 2(m+1)(2k−2m+d−4)c_{k,m+1}^{(d)}=0; explicitly instantiate d=24 (λ=11, Leech Λ24).
- **AffineCoboundaryInvariance.lean:** Define semidirect product law (M1,t1)·(M2,t2)=(M1M2, t1+M1 t2) on SL2(Z)⋉Z² (and mod p); prove associativity/identities; prove conjugation by pure translation (I,v0) sends (M_g,t_g) ↦ (M_g, t_g+(M_g−I)v0), certifying Round33 Track3 zero-gap null control.
- Zero sorrys, standard axioms only.

### Track 2 (Priority 2 — Rank-3/4 Langlands & Heterotic String Lattices): Genus-4 Schottky Form J8 & Genus-3 Miyawaki Lifts
Deliverables: `experiments/pythagorean_zeta_round34_genus34_schottky.py`, `experiments/output_round34_genus34_schottky.txt`.
- **H2A:** Verify unweighted g-tuple Gram-matrix counts r_{E8²}^{(g)}(T_g)−r_{D16+}^{(g)}(T_g) vanish identically for g=1,2,3 on all tested root-shell Gram matrices (confirming S8(Sp_{2g}(Z))={0} for g≤3), and become strictly nonzero at g=4 on the D4 root Gram matrix T_D4 (since D4 embeds differently into E8⊕E8 vs D16+; leading Fourier coefficient of weight-8 Schottky Siegel cusp form J8∈S8(Sp_8(Z))). Verify leading Fourier coefficients/ratios across two distinct 4×4 Gram matrices match known Schottky ratios.
- **H2B:** Compute 3-tuple Gram-matrix counts r_L^{(3)}(T_3) on small positive-definite 3×3 Gram matrices (e.g. A3, A2⊕A1, A1^⊕3) across 24D Niemeier lattices (E8^3, D24+, Λ24), checking consistency with 1D weight-12 genus-3 cusp space S12(Sp_6(Z)) (Miyawaki lift).
- **Falsification:** any nonzero E8²−D16+ difference at g=1,2,3 flags a bug; at g=4 verify ratio across two distinct T4 matches known Schottky-form ratios.

### Track 3 (Priority 3 — Quantum Info & 24D Harmonics): 24D Leech (Λ24) Finite-Energy Quantum MacWilliams LP & Rational Dual Verification
Deliverables: `experiments/pythagorean_zeta_round34_leech_macwilliams.py`, `experiments/output_round34_leech_macwilliams.txt`.
- **H3A:** Extend Round33 Track1 regularized MacWilliams LP from d=8 (λ=3) to d=24 (λ=11, aligned with Gegenbauer24DTower.lean); compute F_LP^{(24)}(Δ_env,σ) for Δ_env∈{0.15,0.20,0.25,0.30}, σ∈[0.15,0.35]; verify F_LP^{(24)}(Δ,σ) ≥ F_{Λ24}(Δ,σ) at every grid point with primal-dual gap <1e-8.
- **H3B:** Convert floating-point LP dual multipliers at two benchmark points into exact fractions.Fraction dual certificates (verify dual feasibility in exact rational arithmetic); compare relative optimality gap ε_gap^{(24)} of 12-mode Λ24-GKP vs ε_gap^{(8)} of 4-mode E8-GKP (and Round32 soft-syndrome E8-GKP+Steane code).

### Track 4 (Priority 4 — Emergent Quantum Chaos & RMT): Level-Spacing Statistics (GUE/GOE/Poisson) of Faure's Emergent Bands & Large-p Affine Gaps (p∈{17,19})
Deliverables: `experiments/pythagorean_zeta_round34_faure_rmt.py`, `experiments/output_round34_faure_rmt.txt`, `experiments/round34_faure_rmt.json`.
- **H4A:** Unfold stabilized imaginary resonance heights {Im(s_n)} inside leading vertical band of `round32_phase_weyl.json` for cusp-free W_no-run and parabolic W_AC (extend T to150 if needed for ≥80 stabilized levels). Compute adjacent gap ratio ⟨r⟩=E[min(δ_n,δ_{n+1})/max(δ_n,δ_{n+1})] and nearest-neighbor spacing P(s) against Poisson 0.3863, GOE 0.5307, GUE 0.5996 with bootstrap 95% CIs.
- **H4B:** Extend Round33 non-coboundary affine SL2(Z)⋉Z² gap Δ_p^aff on W_no_run to p∈{17,19} (cross-validated N∈{24,32,40}, coboundary null control verified <1e-10), testing uniform positive floor.

### Track 5 (Priority 5 — 2D Condensed-Matter/Cavity QED Physics): 2D Spatial-Mode Berggren Cavity QED Vacuum Switch & DC Kubo Conductivity
Deliverables: `experiments/round34_cavity_qed_2d_ldos.py`, `experiments/output_round34_cavity_qed_2d_ldos.txt`, `experiments/round34_cavity_qed_2d_ldos.json`.
- **H5A:** Upgrade Round33 Track5 from 1D chain to 2D tight-binding lattice (16×16 or 20×20 square/honeycomb sheet) coupled to spatially resolved 2D cavity mode profiles g_m(r)∝ψ_m(x,y) computed for 3-aperture Generation-N=2 Berggren cavity (1/20,1/6,1/15) vs matched-width single-aperture control (17/60) vs closed-cavity reference. Compute 2D IPR, LDOS, DC Kubo conductivity σ_DC as function of g_LM∈[0,1.5]; test whether toggling three Branch-B apertures open vs closed gives measurable statistically significant conductance switching contrast.
- **Falsification:** include spatially uniform-coupling null control (same complex poles k_m, flat ψ_m(r)=const) to separate the 3-aperture complex pole spectrum from spatial field focusing. Report both effects honestly.

## PART III: MANDATORY AUDIT & REPOSITORY HYGIENE
1. Create/run `experiments/round34_audit.py` → `experiments/output_round34_audit.txt` independently verifying:
   - exact vanishing of E8²−D16+ at g=1,2,3 and nonzero Schottky separation at g=4 (Track2);
   - exact `fractions.Fraction` dual feasibility and F_LP^{(24)}≥F_{Λ24} at every grid point (Track3);
   - bootstrap CIs on ⟨r⟩ and <1e-10 coboundary null control for p∈{17,19} (Track4);
   - Hermiticity/trace-preserving Lindblad checks and uniform-field null control parity (Track5).
2. Dual Lean 4 build & axiom audit in both `lean/berggren-zeta/` (now 24 modules) and `lean/prove2me-bridge/` (now 13 modules; 37 zero-sorry modules total): 0 sorrys, 0 errors, standard axioms only (propext, Classical.choice, Quot.sound).
3. Brutal errata logging in `ERRATA.md`: every falsified hypothesis, RMT sample-size limitation, 24D LP conditioning caveat, 2D Cavity QED null result.
4. Write `round34/SUMMARY.md` and update `README.md` with concise Round34 summary table linking all new scripts, outputs, JSON datasets, Lean modules.
