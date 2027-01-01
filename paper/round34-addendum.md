# Round-34 addendum: Lean Brandt/Gegenbauer-\(d\)/affine, genus-4 Schottky, 24D Leech LP, Faure RMT, 2D Cavity QED

**Date:** 2027-01-01. All files under `~/newmath`; `~/lean` untouched. Mandatory audit
`experiments/round34_audit.py` → **72/72 PASS** (`experiments/output_round34_audit.txt`).
Full synthesis: `round34/SUMMARY.md`.

## 1. Baseline corrections

`round34/baseline-audit.md` (133/133 checks):
- \(\delta_{AC}=0.8289509286538316\), not `0.703`; Lean proves only upper bound `≤19/20`,
  no two-sided bracket.
- Saito–Kurokawa directive formula \(\tau(p)+p^{10}+p^{11}\) is false; correct is
  \[
  \lambda_{\chi_{12}}(T(p))=a_p(E_4E_6\Delta)+p^{10}+p^{11}
  \]
  giving `2784, 107352` at \(p=2,3\).
- \(D=5\) difference not entire.
- \(\dim S_8(\mathrm{Sp}_{2g}(\mathbb Z))=(1,0,0,1)\) for \(g=1..4\); "S8=0 for g≤3" is
  false at \(g=1\), though genus-1 theta series of \(E_8^2\) and \(D_{16}^+\) agree.
- Affine conjugation sign: \((I,v_0)(M,t)(I,-v_0)=(M,t-(M-I)v_0)\); the directive's
  \(+(M-I)v_0\) corresponds to \((I,-v_0)\). \(M_B\) has determinant \(-1\), not in
  \(SL_2\ltimes\mathbb Z^2\).
- Exact `Fraction` dual certificates certify the rounded finite LP, not the transcendental
  kernel without interval arithmetic.
- `W_no_run` leading band has only 17 roots up to T=100 and 37 up to T=150; ≥80 levels not
  reachable in the leading band.

## 2. Track 1 Lean

- `BrandtHeckeCommutativity.lean`: explicit \(B(2)=[[1,2],[3,0]]\),
  \(B(3)=[[2,2],[3,1]]\), \(B(5)=[[4,2],[3,3]]\); pairwise commuting, Eisenstein \((1,1)\)
  eigenvalues \(3,4,6\), cusp \((2,-3)\) eigenvalues \(-2,-1,+1\); RP bounds; theta-vector
  identities to `QuaternionX011.repCount`.
- `Gegenbauer24DTower.lean`: general \(d\ge3\) `cD d k m`, exact recurrence, formal
  \(d\)-dimensional Laplacian theorem for all \(k\), explicit \(d=24\) (\(\lambda=11\))
  instance, degree-2 witness \(P_2=264(u\cdot v)^2-11\|v\|^2\), consistency with
  `E8HarmonicTower.c`.
- `AffineCoboundaryInvariance.lean`: semidirect product associative/identity/det-one inverse;
  left and right conjugation formulas; coboundary multiplicativity; fixed point `−v0`;
  concrete Round-33 matrices/translations, mod-\(p\) specialization.
- Builds: `berggren-zeta` 8051 jobs (24 modules), `prove2me-bridge` 8732 jobs (13 modules);
  axiom checks exit 0 (283/158 declarations), standard axioms only; no forbidden tokens.

## 3. Track 2 genus-4 Schottky / genus-3 Miyawaki

From `round34/track2-genus34-schottky.md`:
- g=1,2,3: \(r_{E_8^{\oplus2}}^{(g)}(T)-r_{D_{16}^+}^{(g)}(T)=0\) on 33 core and 125
  extended g=3 Gram matrices.
- g=4 at \(T_{D_4}\): \(r_{E_8^{\oplus2}}^{(4)}=7{,}257{,}600\),
  \(r_{D_{16}^+}^{(4)}=2{,}096{,}640\), difference \(5{,}160{,}960=2^{14}3^2\cdot5\cdot7\).
  Ratios over \(D_4,A_4,A_3+A_1,A_2+A_2,A_2+2A_1,A_1^4\):
  \(1,-1,2,6,-12,40\), matching Cléry–van der Geer.
- Genus-3 Niemeier/Miyawaki:
  \[
  15\Theta_{D_{24}^+}-23\Theta_{E_8^3}+8\Theta_{\Lambda_{24}}
  =529{,}920\bigl(X_{12}^{(3)}+70F_{12}^{(3)}\bigr),
  \]
  Siegel operator \(529{,}920\chi_{12}\), cusp part \(37{,}094{,}400F_{12}^{(3)}\).
  Leech shell-2 examples \(r^{(3)}(2N_0)=805{,}620{,}816{,}000\),
  \(r^{(3)}(2I_3)=790{,}314{,}030{,}496{,}000\). Correction: nonzero \(X_{12}^{(3)}\)
  component; not purely cusp.

## 4. Track 3 24D Leech MacWilliams LP

From `round34/track3-leech-macwilliams.md`:
- 20 24D LPs solved status 0; max primal-dual gap `5.768e-17` unnormalized /
  `9.895e-15` normalized (`<1e-8`); \(F_{\rm LP}^{(24)}\ge F_{\Lambda_{24}}\) at all 20
  grid points, min margin `4.49513e-5` at \((0.15,0.15)\).
- Two exact `fractions.Fraction` dual certificates verified, 0 violations over 2000 rational
  shells.
- Mean relative gaps: \(\Lambda_{24}\) `0.232689` vs \(E_8\) `0.102133`; \(\Lambda_{24}\)
  tighter only at \(\sigma=0.15\) (4/20 points).

## 5. Track 4 Faure RMT and affine gaps p=17,19

From `round34/track4-faure-rmt.md`, `experiments/round34_faure_rmt.json`:
- W_AC leading band (137 heights): \(\langle r\rangle=0.535991\), 95% CI
  `[0.496437,0.576296]`; GOE-consistent (z=+0.26), GUE excluded (z=−3.15), Poisson excluded
  (z=+7.42); KS GOE 0.0708 < GUE 0.1232 < Poisson 0.1926.
- W_no_run leading band (37 heights, T≤150): \(\langle r\rangle=0.558580\), CI
  `[0.482143,0.638130]`; rejects Poisson (z=+4.32), cannot separate GOE/GUE; ≥80 levels not
  reachable in leading band; extended Re≥0.20 (81 heights) gives \(\langle r\rangle=0.595268\)
  (exploratory GUE-like).
- Affine gaps: \(\Delta_{17}^{\rm aff}=0.183583189175\),
  \(\Delta_{19}^{\rm aff}=0.157718695748\); N24/32/40 stable
  (max \(|s_{32}-s_{40}|\le7.47e-16\), residuals \(\le2.33e-14\)); min over p=5..19
  `0.105806179622` at p=5; coboundary null max \(|\Delta|=0\),
  max \(|\lambda-1|=5.109e-15<1e-10\).

## 6. Track 5 2D Cavity QED/Kubo

From `round34/track5-cavity-qed-2d.md`:
- Open-vs-closed \(\sigma_{\rm DC}\): `+12.265%` at g=.25 (p=.0078), `+13.695%` at
  g=.50 (p=.0156), not Bonferroni-significant.
- Vs matched single: max \(\sigma_{\rm DC}\) `2.038%`, max IPR20 `1.869%` (all <5%).
- Spatial-focusing effect vs flat coupling: max \(|\sigma|=23.894\%\); pure pole-spectrum
  effect `flat_3ap` vs `flat_single`: max \(|\sigma|=0.005\%\).
- All Hermiticity/Lindblad/Kubo/flat-null/spectral-sum-rule checks PASS.
- Verdict: H5A mixed; 3-aperture-specific switch NOT ESTABLISHED.

## 7. Mandatory audit

`experiments/round34_audit.py` → `output_round34_audit.txt`: **72/72 PASS**, covering
genus-4/3 counts, 24D LP grid and exact certificates, RMT statistics/CI/null, 2D QED
passivity/checks, dual Lean builds/axioms and module counts (24/13), and clean `~/lean`.
