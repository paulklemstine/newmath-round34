# Round 34 Track 4 — Random-matrix level statistics of Faure's band & affine gaps p=17,19

**Date:** 2027-01-01 (Round 34). **Script:** `../experiments/pythagorean_zeta_round34_faure_rmt.py`.
**Output:** `../experiments/output_round34_faure_rmt.txt` (exit 0, 346 lines, runtime `4293.9 s`, 12 workers, BLAS threads 1).
**JSON:** `../experiments/round34_faure_rmt.json` (strict JSON, no NaN/Infinity; keys `script, date, python, numpy, cpus, workers, inputs, settings, benchmarks, H4A, round33_audit, H4B, runtime_seconds, verdicts`).
**Files read first:** `round34/directive.md` (Track 4, Part I), `round33/track3-affine-faure.md`, `experiments/pythagorean_zeta_round33_affine_faure.py`, `experiments/round33_affine_faure.json`, `experiments/output_round33_affine_faure.txt`, `round32/track1-phase-weyl.md`, `experiments/round32_phase_weyl.json`, `experiments/output_round32_phase_weyl.txt`, `round31/weyl-bgs.md`, `experiments/round31_weyl_resonances.json`, `round25/transfer-subtree-audit.md`, `round26/frontier3-ruelle.md`, plus the reused code in `experiments/pythagorean_zeta_round32_phase_weyl.py` and `experiments/pythagorean_zeta_round29_complex_ruelle.py`.
**Read-only check:** `/home/raver1975/lean` and `/home/raver1975/newmath/lean` were not modified; only the Round-34 script, output, JSON and this report were written under `~/newmath`.

**Deliverables and run record.**
- `experiments/pythagorean_zeta_round34_faure_rmt.py` — single reproducible script (H4A + H4B + Round-33 audit).
- `experiments/output_round34_faure_rmt.txt` — stdout of that script, exit 0, 346 lines.
- `experiments/round34_faure_rmt.json` — full machine-readable record (273,026 bytes).
- `round34/track4-faure-rmt.md` — this report.
- Command: `cd ~/newmath/experiments && python3 pythagorean_zeta_round34_faure_rmt.py > output_round34_faure_rmt.txt`.
- Runtime: `4293.9 s` total (W_no_run extension `631.8 s`; W_AC extension `2538.5 s`; H4B `1121.9 s`; benchmarks `0.9 s`).
- Workers: 12; BLAS threads: 1 (`OPENBLAS_NUM_THREADS=OMP_NUM_THREADS=MKL_NUM_THREADS=1`).
- The script reads only `round32_phase_weyl.json`, `round31_weyl_resonances.json`, `round33_affine_faure.json` and the three imported Round-29/32/33 modules.
- No network access and no writes outside `~/newmath/experiments` (script/output/JSON) and `~/newmath/round34` (this report).

## 0. Verdict box

1. **Definitions fixed.** Leading vertical band := Round-32 protocol strip `sigma0=0.25 <= Re(s) <= delta(W)`, with `delta(W_no_run)=0.3980730046629834`, `delta(W_AC)=0.8289509286538316`. Heights are `t_n=Im(s_n)>0`, sorted. Unfolding: OLS fit `log(rank)=log C + beta log t`; map `u_n=C t_n^beta`; gaps `delta_n=u_{n+1}-u_n`, normalised to mean 1. Adjacent gap ratio `r_n=min(delta_n,delta_{n+1})/max(delta_n,delta_{n+1})`; 95% CIs are 10,000-resample nonparametric bootstraps of the `r_n` values (seed `20260101`).
2. **Benchmark verification.** Exact Poisson `<r> = 2 ln 2 - 1 = 0.386294361120`. Large-N MC: GOE(50x50) `0.529141+/-0.000878` (ref `0.5307`, 1.8 SE), GUE(40x40) `0.600437+/-0.001292` (ref `0.5996`, 0.6 SE), Poisson MC `0.386056+/-0.000442`. The 2x2 Wigner surmise gives `0.570796` (GOE) / `0.636620` (GUE), which are **not** the exact large-N benchmarks; `P(s)` KS uses large-N GOE/GUE MC samples and exact Poisson `e^{-s}`.
3. **H4A main result (W_AC, >=80 levels achieved).** On 137 positive heights in the leading band (139 band roots, 2 real excluded; Im<=100.096743): `<r>=0.535991`, 95% CI `[0.496437, 0.576296]`, SE `0.020172`, `n_r=135`, `beta=1.605295`. CI excludes Poisson (`z=+7.42`) and GUE (`z=-3.15`), contains GOE (`z=+0.26`). KS distances: Poisson `0.192586`, GOE `0.070754`, GUE `0.123214`. **W_AC leading band is consistent with GOE level repulsion, inconsistent with Poisson and GUE at this CI.**
4. **H4A W_no_run leading band (<80 levels).** The Round-32 atlas has 16 positive heights (`<r>=0.560126`, CI `[0.443978,0.685410]`). A direct N=128 scan of `Re in [0.20,0.40]`, `Im in [0,150]` (194,481 points; 173 minima, 170 roots, all stable at N=160) gives **37** positive heights in `Re in [0.25,0.398073]` (Im `5.242776..147.614834`): `<r>=0.558580`, CI `[0.482143,0.638130]`, SE `0.039873`, `beta=1.032331`. CI excludes Poisson (`z=+4.32`, KS `0.254867`) but contains GOE (`z=+0.70`, KS `0.181668`) and GUE (`z=-1.03`, KS `0.255630`). **Level repulsion vs Poisson is present; GOE vs GUE is unresolved at 37 levels.**
5. **H4A W_no_run extended band Re>=0.20 (exploratory only).** Adding 44 roots with `Re in [0.20,0.25)` gives 81 positive heights up to `Im=149.749127`: `<r>=0.595268`, CI `[0.540904,0.648794]`, SE `0.027699`, `beta=1.250236`; KS Poisson `0.273073`, GOE `0.111831`, GUE `0.096495`. CI contains GUE (`z=-0.16`), excludes Poisson (`z=+7.54`) and GOE (`z=+2.33`). **This mixes in resonances below the Round-32 leading-band strip and is not a leading-band result**; it is reported only because it reaches >=80 levels. Its minimum spacing `0.005254` and 3 spacings `<0.25` also warn that it is not a clean single repulsion sequence.
6. **H4A atlas baselines (T<=100).** W_no_run 16 positive heights: `<r>=0.560126`, CI `[0.443978,0.685410]`; W_AC 48 positive heights: `<r>=0.527162`, CI `[0.460337,0.594809]`, GOE inside, GUE and Poisson excluded (`n_r=46`). All five sets reject Poisson by at least `z=2.80`; normalized spacing `CV` is `0.50-0.74` (Poisson = 1).
7. **H4B main result.** For the gauge-covariant block operator with `t_A=(1,0)`, `t_C=(0,1)`:
   - `p=17`: `sigma1^aff=0.214489815488+7.985051702873i`, **`Delta_17^aff=0.183583189175`**, accepted at N=24,32,40, `|s32-s40|=8.921e-16`, max residual `2.332e-14`.
   - `p=19`: `sigma1^aff=0.240354308915+0.512495285752i`, **`Delta_19^aff=0.157718695748`**, accepted at N=24,32,40, `|s32-s40|=7.468e-16`, max residual `4.332e-15`.
   Over `p in {5,7,11,13,17,19}` all six gaps are strictly positive; the minimum remains `0.105806179622` at `p=5` (`Delta/delta=0.265796`); p=17 is the largest (`0.183583`, `0.461180`), p=19 is `0.157719` (`0.396205`). **A uniform positive floor is numerically supported on these six primes; it does not decay with p.** No theorem `inf_p Delta_p^aff>0` is proved.
8. **H4B falsification controls: PASS.** Coboundary null control `t_g=(M_g-I)v0`, `v0=(1,2)` (`t_A^null=(-1,-1)`, `t_C^null=(4,0)`): for all six `(p,N)` cases, `p in {17,19}`, `N in {24,32,40}`, `Delta_null=0` exactly and `max |lambda-1|=5.109e-15 < 1e-10` (`max |Delta_null|=0.0`). Linear lift `t=0`, N=40: `min|1-lambda|=3.997e-15` (p=17), `3.779e-15` (p=19). Main lift has no common fixed point mod p; null lift has the unique fixed point `-v0 mod p`; the nonzero dual orbit is a single orbit of size `p^2-1` (288, 360), and block translations span `F_p^2` (rank 2).
9. **Round-33 audit: 32/32 PASS, no corrections.** `Delta_p^aff=delta-Re(sigma1^aff)` exactly for p=5,7,11,13; winners accepted at N=24,32,40; `max |Delta_null|=0`, `max |lambda-1|=7.333e-15`; block coboundary identities, `delta_N`, fixed points, single orbits all reproduced; literal fixed-xi twist still fails the null control (`Delta_lit` in `[0.004409,0.021261]`).

## 1. Exact definitions, operators, and benchmark checks

**Generators and blocks.** `M_A=[[2,-1],[1,0]]`, `M_B=[[2,1],[1,0]]`, `M_C=[[1,2],[0,1]]`, `F_M(u)=(c+du)/(a+bu)`: `F_A=1/(2-u)`, `F_B=1/(2+u)`, `F_C=u/(1+2u)`. For `W_no_run` blocks `w=A^n C^m`, `m,n in {1,2}`: `M_w=M_A^n M_C^m`, `t_w=t_{A^n}+M_A^n t_{C^m}` with `t_A=(1,0)`, `t_C=(0,1)`:

| (m,n) | `M_w` | `t_w` main | `t_w` null (`v0=(1,2)`) |
|---|---|---|---|
| (1,1) | `[[2,3],[1,2]]` | `[0,0]` | `[7,3]` |
| (1,2) | `[[3,4],[2,3]]` | `[1,0]` | `[10,6]` |
| (2,1) | `[[2,7],[1,4]]` | `[3,2]` | `[15,7]` |
| (2,2) | `[[3,10],[2,7]]` | `[5,3]` | `[22,14]` |

**Affine transfer operator (H4B).** On `[0,1] x F_p^2`, `(L_s f)(x,v)=sum_w D_{n,m}(x)^{-2s} f(F_w(x), M_w v+t_w)`. Fourier transforming in `v` gives the gauge-covariant block operator on the character orbit `xi_out in F_p^2\{0}`:
`(hat L_{s,xi} hat f)(x,xi_out)=sum_{m,n in {1,2}} D_{n,m}(x)^{-2s} exp(2*pi*i*(xi_in.t_w)/p) hat f(F_{A^n C^m}(x),xi_in)`, `xi_in=M_w^{-T} xi_out`. The `xi=0` sector is the untwisted operator with eigenvalue 1 at `s=delta(W_no_run)`; `Delta_p^aff=delta(W_no_run)-max_{xi != 0} Re sigma1^aff(p,xi)`. For p=17,19 the nonzero orbit is a single orbit, so the maximum is over equal values.

**Coboundary gauge identity (exact).** For `t_g=(M_g-I)v0`, induction gives `t_w=(M_w-I)v0`. With `G_xi=exp(2*pi*i*xi.v0/p)`, `G_xi/G_{M_w^{-T}xi}=exp(2*pi*i*(M_w^{-T}xi).t_w/p)`, so `tilde L(t)=G tilde L(0) G^{-1}`. The affine action has fixed point `-v0 mod p`; the delta function there is invariant, the leading eigenvalue is exactly 1 at `s=delta`, hence `Delta_p^aff=0` exactly for the null lift.

**Benchmark verification.** Exact Poisson `<r>=2 int_0^1 r/(1+r)^2 dr = 2 ln 2 - 1 = 0.386294361120`; references GOE `0.5307`, GUE `0.5996` (large-N ensemble values). This run's MC checks: Poisson `0.386056+/-0.000442` (`n_r=399999`), GOE `0.529141+/-0.000878` (`n_r=83962`), GUE `0.600437+/-0.001292` (`n_r=31896`). `P(s)` comparison uses `P_Poisson(s)=e^{-s}`, the large-N GOE MC sample (83,962 spacings) and the large-N GUE MC sample (31,896 spacings), all mean-1 normalised. The 2x2 Wigner-surmise values are stored in the JSON only as a reference.

## 2. H4A data sets and stabilized level counts

| set | source | band | roots | positive `Im` heights | max `Im` |
|:---|:---|:---|:---:|:---:|:---:|
| `W_no_run_atlas_T100_band` | round32 JSON accepted unique | `Re in [0.25,0.398073]`, `Im<=100` | 17 | 16 | 64.132461 |
| `W_no_run_T150_band` | N=128/160 extension | `Re in [0.25,0.398073]`, `Im<=150` | 38 | 37 | 147.614834 |
| `W_no_run_T150_extended_Re0.20` | same extension | `Re in [0.20,0.398073]`, `Im<=150` | 82 | 81 | 149.749127 |
| `W_AC_atlas_T100_band` | round32 JSON accepted unique | `Re in [0.25,0.828951]`, `Im<=100` | 50 | 48 | 49.885093 |
| `W_AC_T100_band_N128` | N=128/160 extension | `Re in [0.25,0.828951]`, `Im<=100.1` | 139 | 137 | 100.096743 |

**W_no_run bounded extension.** Direct N=128 discovery scan: `Re in [0.20,0.40]` step `0.0025` (81 values), `Im in [0,150]` step `0.0625` (2401 values), 194,481 points, threshold 0.5; 173 local minima/seeds; Newton at N=128 gave 170 unique roots with residual `<=1e-6`; all 170 were cross-checked at N=160 (`|s128-s160|<1e-6`, residual `<=1e-6`). Scan runtime `625.2 s`, extension total `631.8 s`. The script labels the 81-height set `extended_Re0.20`; it is the only W_no_run set reaching >=80 positive heights.

**W_AC bounded extension.** All 217 N=64 candidates of `round31_weyl_resonances.json` (149 inside the protocol strip, 68 outside; 203 unique seeds) were refined at N=128 (187 unique roots, residual `<=1e-6`) and cross-checked at N=160 (all 187 stable, `|s128-s160|<1e-6`). Filtering converged values to `0.25<=Re<=delta_AC` leaves 139 roots (137 positive `Im`). One root refined to `Im=100.096743` (`Re=0.331992`), 0.0967 above the T=100 discovery ceiling; excluding it gives 136 positive heights, `<r>=0.536815`, CI `[0.497615,0.576829]`, same verdict. Extension runtime `2538.5 s`. A T=100..150 W_AC scan was **not** run because the T<=100 set already gives 137 positive stabilized levels (>=80).

## 3. H4A results: adjacent gap ratio and spacing distribution

Primary power-law unfolding; 95% bootstrap CIs from 10,000 resamples of the `r_n` values.

| set | `n` heights | `n_r` | `beta` | `C` | raw mean gap | `<r>` | 95% CI | `z` vs Pois / GOE / GUE |
|:---|---:|---:|---:|---:|---:|---:|:---|:---|
| W_no_run atlas T100 band | 16 | 14 | 0.977975 | 0.250229 | 0.891841 | 0.560127 | [0.443978, 0.685410] | +2.80 / +0.47 / -0.64 |
| W_no_run T150 band | 37 | 35 | 1.032331 | 0.215196 | 1.003966 | 0.558580 | [0.482143, 0.638130] | +4.32 / +0.70 / -1.03 |
| W_no_run T150 extended Re>=0.20 | 81 | 79 | 1.250236 | 0.150643 | 0.972647 | 0.595268 | [0.540904, 0.648794] | +7.54 / +2.33 / -0.16 |
| W_AC atlas T100 band | 48 | 46 | 1.760253 | 0.054327 | 1.089541 | 0.527162 | [0.460337, 0.594809] | +4.12 / -0.10 / -2.12 |
| W_AC T100 band N128 | 137 | 135 | 1.605295 | 0.089183 | 1.051110 | 0.535991 | [0.496437, 0.576296] | +7.42 / +0.26 / -3.15 |

**Benchmark values:** Poisson `0.386294`, GOE `0.5307`, GUE `0.5996`; `z=(<r>-benchmark)/SE_boot`. CI inclusion flags are in the JSON.

**Spacing distribution `P(s)` (unfolded, mean 1):**

| set | SD | min s | max s | KS Poisson | KS GOE large-N | KS GUE large-N |
|:---|---:|---:|---:|---:|---:|---:|
| W_no_run atlas T100 band | 0.631468 | 0.412683 | 2.363367 | 0.271461 | 0.284656 | 0.358738 |
| W_no_run T150 band | 0.610670 | 0.327762 | 2.471702 | 0.254867 | 0.181668 | 0.255630 |
| W_no_run T150 extended Re>=0.20 | 0.501981 | 0.005254 | 3.041303 | 0.273073 | 0.111831 | 0.096495 |
| W_AC atlas T100 band | 0.736803 | 0.035754 | 3.598952 | 0.204280 | 0.131969 | 0.181776 |
| W_AC T100 band N128 | 0.651417 | 0.030351 | 3.243975 | 0.192586 | 0.070754 | 0.123214 |

**`P(s)` histogram (bin width 0.25), W_AC T100 band N128, 136 spacings**, observed density at bin midpoints `0.125,0.375,...,2.875`: `[0.2353, 0.6471, 0.7941, 0.7059, 0.7059, 0.2647, 0.1176, 0.2059, 0.1176, 0.0588, 0.0000, 0.0588]` plus `3` spacings `>3.00`; Poisson `[0.8825, 0.6873, 0.5353, 0.4169, 0.3247, 0.2528, 0.1969, 0.1534, 0.1194, 0.0930, 0.0724, 0.0564]`; GOE Wigner `[0.1940, 0.5275, 0.7224, 0.7533, 0.6540, 0.4893, 0.3208, 0.1862, 0.0962, 0.0444, 0.0184, 0.0068]`; GUE Wigner `[0.0497, 0.3812, 0.7702, 0.9365, 0.8191, 0.5521, 0.2968, 0.1297, 0.0466, 0.0139, 0.0035, 0.0007]`. Full 12-bin tables for all five sets are in `output_round34_faure_rmt.txt` and the JSON.

**Unfolding sensitivity.** Linear / quadratic log-polynomial unfolding give: W_no_run atlas `0.559022 / 0.560414`; W_no_run T150 band `0.559359 / 0.557962`; W_no_run extended `0.595633 / 0.595214`; W_AC atlas `0.527417 / 0.528435`; W_AC N128 `0.536428 / 0.536437`. All shift by `<0.002`, far below the bootstrap SEs.

**Interpretation and falsification.**
- The Poisson hypothesis (`<r>=0.3863`, `P(s)=e^{-s}`) is rejected for every set, including the 16-height W_no_run atlas (95% CI lower endpoint `0.44398 > 0.38629`). Level repulsion is observed.
- W_AC (137 levels) is centred on GOE (`0.535991` vs `0.5307`, `z=+0.26`; KS `0.0708`) and excludes GUE (`0.5996`, `z=-3.15`; KS `0.1232`). This is the strongest significance available here and is consistent with a real (time-reversal symmetric) transfer operator rather than a unitary/GUE ensemble.
- W_no_run in the leading band has only 37 positive stable heights up to T=150. It rejects Poisson but its CI `[0.482,0.638]` covers both GOE and GUE; no GOE/GUE claim is made.
- The W_no_run extended band (Re>=0.20, 81 heights) is GUE-like (`0.5953`, `z=-0.16`; KS GUE `0.0965` vs GOE `0.1118`) and rejects GOE at `z=+2.33`, but includes 44 resonances with `Re in [0.20,0.25)` outside the Round-32 protocol strip, has minimum spacing `0.005254`, and 3 spacings below `0.25`. It is a bounded exploratory result, not a leading-band claim.
- All observed `CV` values `0.50-0.74` are below the Poisson value 1; no set is consistent with complete Poisson lack of correlation.

## 4. Round-33 baseline audit (no corrections)

`round33_audit` in the JSON contains all 32 checks; every one passes.
- `delta(W_no_run)=0.3980730046629834` equals `round32_phase_weyl.json` `delta.adopted.W_no_run` (diff 0.0).
- For p=5,7,11,13, `delta - Re(sigma1_aff)` reproduces `Delta_p_aff` to `<1e-15`: `0.1058061796222608`, `0.1311285916364296`, `0.1710613775151987`, `0.17210497912865735`.
- All four winners are accepted at N=24,32,40 with `|s32-s40|` in `[2.22e-16, 1.443e-15]` and max residual in `[3.14e-15, 4.648e-12]`.
- Recomputed `delta_N` at N=24,32,40: `0.3980730046629831`, `0.3980730046629832`, `0.3980730046629830`, matching the Round-33 JSON; null-control rows have `max |Delta_null|=0` and `max |lambda-1|=7.333e-15`.
- `t_A^null=(-1,-1)`, `t_C^null=(4,0)`; all four block coboundary identities hold; `-v0 mod p` is the unique null fixed point; main lift has no fixed point; orbits are single orbits of size `p^2-1`; literal fixed-xi twist gives `Delta_lit` `0.004409..0.021261 > 0`.
- **Corrections to Round 33:** none. The baseline values and the `Delta_p^aff` formula are independently reproduced.

## 5. H4B results: affine gaps at p=17,19

**Exact algebra (recomputed here).**

| p | main fixed points (A,C) | main fixed points (A,B,C) | null fixed point | orbit size | single orbit | rank(t_w main/null) |
|---:|:---|:---|:---:|:---:|:---:|:---:|
| 17 | `[]` | `[]` | `(16,15)` = `-v0` | 288 | True | 2 / 2 |
| 19 | `[]` | `[]` | `(18,17)` = `-v0` | 360 | True | 2 / 2 |

**Discovery at N=8** (8241 scan points, Re `0..0.40` step 0.01, Im `0..10` step 0.05, k=4, ncv=12, tol `1e-6`, threshold 0.30):
- `p=17`: 0 NaN, 92 local minima/seeds, 24 unique N=8 roots, 764.6 s; top: `0.214458+7.985256i`, `0.214159+0.917312i`, `0.213816+6.490081i`, `0.211940+2.034275i`.
- `p=19`: 0 NaN, 29 local minima/seeds, 19 unique N=8 roots, 285.9 s; top: `0.240354+0.512495i`, `0.232228+0i`, `0.224613+7.605256i`, `0.224310+6.641844i`.

**Cross-validation at N=24,32,40** (all top 4 candidates per prime accepted; no candidate with Re above a winner rejected):

| p | rank | `Re sigma1` | `Im sigma1` | `Delta_p^aff` | `|s32-s40|` | max residual | accepted |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| 17 | 1 | 0.214489815488 | 7.985051702873 | 0.183583189175 | 8.921e-16 | 2.332e-14 | YES |
| 17 | 2 | 0.214158819724 | 0.917312495441 | 0.183914184939 | 1.333e-15 | 9.167e-15 | YES |
| 17 | 3 | 0.213775803228 | 6.490032649865 | 0.184297201435 | 6.689e-15 | 1.288e-14 | YES |
| 17 | 4 | 0.211940174463 | 2.034275334520 | 0.186132830200 | 1.299e-15 | 1.401e-14 | YES |
| 19 | 1 | 0.240354308915 | 0.512495285752 | 0.157718695748 | 7.468e-16 | 4.332e-15 | YES |
| 19 | 2 | 0.232227957228 | -0.000000000000 | 0.165845047435 | 4.277e-15 | 7.127e-15 | YES |
| 19 | 3 | 0.224550998813 | 7.605148553370 | 0.173522005850 | 8.921e-16 | 1.672e-14 | YES |
| 19 | 4 | 0.224287983448 | 6.641800898698 | 0.173785021215 | 1.814e-15 | 6.583e-15 | YES |

**Full p table** (`Delta_p^aff = 0.3980730046629834 - Re(sigma1)`):

| p | source | `Re sigma1` | `Im sigma1` | `Delta_p^aff` | `Delta/delta` | `|s32-s40|` |
|---:|:---|---:|---:|---:|---:|---:|
| 5 | Round 33 | 0.292266825041 | 9.657515828925 | 0.105806179622 | 0.265795918 | 2.220e-16 |
| 7 | Round 33 | 0.266944413027 | 8.262808842995 | 0.131128591636 | 0.329408400 | 1.443e-15 |
| 11 | Round 33 | 0.227011627148 | 0.483890500504 | 0.171061377515 | 0.429723632 | 7.216e-16 |
| 13 | Round 33 | 0.225968025534 | 9.824461678133 | 0.172104979129 | 0.432345266 | 8.327e-16 |
| 17 | **this work** | 0.214489815488 | 7.985051702873 | **0.183583189175** | 0.461179701 | 8.921e-16 |
| 19 | **this work** | 0.240354308915 | 0.512495285752 | **0.157718695748** | 0.396205455 | 7.468e-16 |

Minimum over `p in {5,7,11,13,17,19}`: `0.105806179622` at `p=5`; all gaps strictly positive. `Delta_17^aff` is the largest (`0.1836`); `Delta_19^aff=0.1577` is above the p=11/13 values and above the p=5 floor. The sequence is not monotone, only bounded away from 0.

**Coboundary null control (`t_A^null=(-1,-1)`, `t_C^null=(4,0)`):**

| p | N | `s_null Re` | `s_null Im` | `|s_null-delta|` | `|lambda-1|` at delta | `Delta_null` |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 24 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 3.998e-15 | 0.000e+00 |
| 17 | 32 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 4.002e-15 | 0.000e+00 |
| 17 | 40 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 5.109e-15 | 0.000e+00 |
| 19 | 24 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 3.331e-15 | 0.000e+00 |
| 19 | 32 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 4.441e-15 | 0.000e+00 |
| 19 | 40 | 0.398073004663 | 0.000000000000 | 0.000e+00 | 5.107e-15 | 0.000e+00 |

`max |Delta_null|=0.0`, `max |lambda-1|=5.1086e-15 < 1e-10`: **PASS**. Linear lift `t=0`, N=40: `min|1-lambda|=3.997e-15` (p=17), `3.779e-15` (p=19), common fixed point `(0,0)`.

## 6. Proved / numerical / limitations ledger

**Proved or exact algebra (independent of numerics).**
- Affine composition law and block tables for `w=A^n C^m`; for `t_g=(M_g-I)v0` the exact identity `t_w=(M_w-I)v0` on all four blocks, with `t_A^null=(-1,-1)`, `t_C^null=(4,0)` for `v0=(1,2)`.
- Coboundary gauge conjugation `tilde L(t)=G tilde L(0) G^{-1}` implies `Delta_p^aff=0` exactly for the null lift. Null lift has unique fixed point `-v0 mod p`; main lift has none mod 17,19; the nonzero dual character orbit is a single orbit of size `p^2-1` (288, 360).
- Exact Poisson adjacent-ratio mean `2 ln 2 - 1 = 0.386294361120`; definitions of unfolding, adjacent gap ratio and bootstrap.

**Numerical / computer-assisted (finite N, finite T, finite p set, finite grid).**
- H4A: 5 RMT sets (16, 37, 81, 48, 137 positive heights) with `<r>`, 95% bootstrap CIs, `P(s)` KS distances and histograms in `output_round34_faure_rmt.txt` / JSON.
- W_no_run N=128 scan: 194,481 points, 173 minima, 170 stabilized roots at N=128/160; W_AC N=128/160 refinement: 187 stabilized roots from 217 N=64 candidates.
- H4B: `Delta_17^aff=0.183583189175`, `Delta_19^aff=0.157718695748`; all six p in `{5,7,11,13,17,19}` positive, min `0.105806179622` at p=5; null control max residual `5.109e-15`; Round-33 audit 32/32 pass.

**Failed / not established / limitations.**
- **H4A >=80 leading-band levels for W_no_run not achieved.** At T=150, `Re in [0.25,delta_no_run]` contains 37 positive stabilized heights. Reaching 80 in that strip would require `T~450`, where Chebyshev resolution requires `N~500` (N=128 already costs ~0.035 s per operator evaluation, so a full scan is ~10^5 CPU-seconds or more); this is far beyond the bounded scan budget. The extended band `Re>=0.20` reaches 81 heights but includes resonances outside the Round-32 leading-band definition and is exploratory only.
- **H4A GOE vs GUE for W_no_run is unresolved** (CI covers both). W_AC favours GOE over GUE at the 95% level, but the resonance list uses Round-31 N=16 discovery (scan resolution limits completeness; no proof every high-Im resonance is found), and the W_AC sample contains one root refined to `Im=100.0967`, slightly above 100. Excluding it gives `<r>=0.536815`, CI `[0.497615,0.576829]`, unchanged.
- **Bootstrap CI caveat:** the nonparametric bootstrap resamples adjacent ratios and conditions on the fitted unfolding; it does not include unfolding-model uncertainty. The linear/log-polynomial sensitivity shift is `<0.002`, well below the SE.
- **P(s) caveat:** with 36-136 spacings histogram bins are sparse; GOE/GUE large-N MC reference samples have finite size (83,962 / 31,896 spacings).
- **H4B not a theorem:** finite primes `{5,7,11,13,17,19}`, finite Chebyshev `N<=40`, discovery box `Re in [0,0.40]`, `Im in [0,10]`, N=8 grid and thresholds. The uniform floor `inf_p Delta_p^aff>0` is numerical evidence only.
- **Round-33 literal fixed-xi twist erratum remains:** the gauge-covariant block operator is required for the coboundary null control; the literal scalar twist still gives `Delta_lit>0` and is not used for H4B.

## 7. Reproduce

```
cd ~/newmath/experiments
python3 pythagorean_zeta_round34_faure_rmt.py > output_round34_faure_rmt.txt
```
The script imports `pythagorean_zeta_round32_phase_weyl.py`, `pythagorean_zeta_round29_complex_ruelle.py` and `pythagorean_zeta_round33_affine_faure.py` from `~/newmath/experiments`, reads `round32_phase_weyl.json`, `round31_weyl_resonances.json` and `round33_affine_faure.json`, and writes only `output_round34_faure_rmt.txt` and `round34_faure_rmt.json` inside `~/newmath/experiments`. The recorded run took `4293.9 s` on 12 workers (exit 0).
