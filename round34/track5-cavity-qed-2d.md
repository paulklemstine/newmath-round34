# Round 34 Track 5 — 2D spatial-mode Berggren cavity QED vacuum switch & DC Kubo conductivity (H5A)

**Date:** 2027-01-01. **Script:** `experiments/round34_cavity_qed_2d_ldos.py` (1490 lines; exit 0; script runtime `491.97 s`, wall `494.49 s`).
**Output:** `experiments/output_round34_cavity_qed_2d_ldos.txt` (514 lines). **JSON atlas:** `experiments/round34_cavity_qed_2d_ldos.json` (721,372 bytes).
**Files read first:** `round34/directive.md` (Track 5, Part I); `round33/track5-cavity-qed.md`, `experiments/round33_cavity_qed_berggren.py`, `round33_cavity_qed_berggren.json`, `output_round33_cavity_qed_berggren.txt`; `round32/track4-semiclassical.md`, `experiments/round32_semiclassical_poles.json`; `round31/track4-3aperture.md`, `experiments/round31_cavity_3aperture_2d.json`; `round32/track1-phase-weyl.md`, `experiments/round32_phase_weyl.json`; `ERRATA.md` §16-17.
`/home/raver1975/lean` was never modified.

## 0. Verdict box

1. **H5A verdict: MIXED / NEGATIVE for a 3-aperture-specific switch.** The literal any-observable rule (`|shift|>=5%` and `p<0.05` vs both matched single aperture and flat uniform-coupling null) fires only at `g=0.50`, and only through the ill-conditioned two-size `D2_scale` (`+21.664%` vs single, `se 5.948%`, bootstrap 95% CI `[+9.741,+40.102]%`, exact sign-flip `p=0.0234`). Zero conductance/IPR-specific points pass (`specific_positive_points: []`).
2. **Open-vs-closed conductance switching exists only at weak coupling.** `sigma_DC` at `L=20, eta=0.08` in units `e^2/hbar` (spinless): `g=0.25` `2.409080` vs `2.145890` (`+12.265%`, diff SE `0.055930`, CI `[+7.173,+17.747]%`, `p=0.0078`); `g=0.50` `2.204596` vs `1.939039` (`+13.695%`, CI `[+6.897,+19.838]%`, `p=0.0156`); `g=0.75` `+5.142%` (`p=0.1094`); `g=1.00,1.25,1.50` `+0.785%, -0.460%, -0.687%` (`p=0.789,0.867,0.812`). With `S=8` samples the minimum non-zero exact two-sided sign-flip `p` is `2/256=0.0078125`, larger than Bonferroni `0.05/7=0.007143`; **no point survives Bonferroni correction**.
3. **The matched single-aperture control removes the 3-aperture-specific claim.** Max `|3ap-single|` over all `g`: `sigma_DC 2.038%` (`g=1.50`, `p=0.0625`), `IPR20 1.869%` (`g=0.25`, `p=0.0156`), `LDOS20 0.631%`, `LDOS_contrast 1.008%` — all `<5%`; only `D2_scale` exceeds 5% at one non-monotone point (`g=0.50`). `single` also shows the same large effect relative to the flat null (`sigma_DC -22.309%`, `IPR20 -13.878%`).
4. **Uniform-coupling null separates the mechanisms.** With identical 3-aperture poles and flat profiles (`flat_3ap`, rank-1 `B`), `3ap-flat_3ap` is large and significant at `g=1.50`: `sigma_DC -23.894%` (`p=0.0078`), `IPR20 -13.717%` (`p=0.0078`), `LDOS20 -7.841%`, `LDOS_contrast -3.457%`. Pure pole-spectrum effect (`flat_3ap-flat_single`, same flat profiles, different poles): max `|sigma_DC| 0.005%`, max `|IPR20| 0.673%` (`p=0.2344`). Loss effect (`3ap-3ap_lossless`): max `|sigma_DC| 0.189%`, `|IPR20| 0.578%`.
5. **All mandatory checks pass.** Hermiticity residuals `0.000e+00`; anti-Hermitian part matches `-i diag(0,gamma)` to `0.000e+00`; Lindblad trace max `1.110e-16`; clean Hermitian Kubo real-space vs analytic k-space residual `0.000e+00`; spectral Green's function vs LU `2.279e-15`; flat null unit norms and rank 1; spectral sum rule `264.000000` for 264 states (residual `8.495e-07`); passivity max `Im E = -5.873e-08`.
6. **Main caveat.** Reduced finite-size (`20x20`, `16x16`) single-excitation non-Hermitian model with `S=8` phase samples and finite broadening `eta=0.08`; cavity mode shapes are finite-volume Laplacian eigenfunctions with Dirichlet apertures, not BEM resonance mode shapes.

## 1. Exact model and parameters

### 1.1 2D electronic sheet
`L x L` periodic square lattice, `L in {20,16}` (`N=L^2=400,256`), `t=1`, deterministic separable 2D Aubry-Andre potential:
```
H_el = -t sum_{<r,r'>} (c_r^dag c_r' + h.c.) + sum_r V_r c_r^dag c_r
V_(x,y) = 2*lambda*[cos(2*pi*alpha*x + phi_x) + cos(2*pi*alpha*y + phi_y)] - mean(V)
lambda=0.5, alpha=(sqrt(5)-1)/2=0.618033988749895
phi_x=2*pi*s/S, phi_y=2*pi*((3*s) mod S)/S, S=8, s=0..7
```
All comparisons are paired across the same phase sample and the same `H_el`; `V` is zero-mean so `mu=0` is the band centre.

### 1.2 2D cavity modes from a finite-volume Laplacian
Cell-centred 5-point stiffness on `[0,1]^2`, `N_grid=80`, `h=1/80`:
```
(K psi)_p = sum_{nb in domain}(psi_p-psi_nb)/h^2 + 2*f_i*psi_p/h^2   (top row j=N-1)
f_i = |[(i h,(i+1)h) intersect A]|/h,   sum_i f_i*h = |A| exactly
K psi_m = lambda_m psi_m,  k_m(FD)=sqrt(lambda_m)
```
- **3-aperture (Generation N=2 Berggren B-gaps):** `(1/5,1/4)` width `1/20`, `(1/3,1/2)` width `1/6`, `(3/5,2/3)` width `1/15`; exact total `1/20+1/6+1/15=17/60` (asserted with `fractions.Fraction`).
- **Matched single aperture:** `(11/40,67/120)`, width `67/120-11/40=17/60` (asserted).
- **Closed reference:** no apertures (Neumann walls).
- The `2*f_i/h^2` term is the exact Dirichlet ghost term (`psi_ghost=-psi_center` on a fully open face); printed aperture overlap is `0.283333333333` for both open geometries and `0` closed.
- Profiles are bilinearly sampled at electronic site centres `((i+0.5)/L+1/(2*N_grid), (j+0.5)/L+1/(2*N_grid))` (half-FD-cell offset avoids exact nodal coalescence of the closed `p=16` mode at `L=16`), then each column is normalized to unit 2-norm (`||B[:,m]||_2=1`). Flat null uses `psi_m(r)=1/sqrt(N)` for all `m` (rank 1).

### 1.3 Complex poles and full Hamiltonian
From `experiments/round32_semiclassical_poles.json`, band `k_center=50.0`: keep the `M=8` poles with smallest `gamma=-2 Im k>0` (Round-33 selection rule), sort by `Re k` ascending, and pair rank-wise with FD modes sorted by `k_FD` ascending.
```
H_tot(g) = [[ H_el,                 g B                  ],
             [ g B^T,  diag(omega_m - omega_c - i gamma_m/2) ]]
B real N x 8, ||B[:,m]||_2=1, omega_c=50.0.
```
`H_tot` is complex symmetric and exactly Hermitian at `gamma=0`. Band 50.0 is chosen because its wavelength `2*pi/50=0.1257` is `2.51` lattice spacings at `L=20` and `2.01` at `L=16`; the Round-33 band `k_center=300` has wavelength `0.0209`, below the 16x16/20x20 sheet resolution.
**Configurations:** `3ap` (3ap profiles+poles), `single` (single profiles+poles), `closed` (closed Neumann profiles+closed FD real frequencies, `gamma=0`), `flat_3ap` (flat+3ap poles), `flat_single` (flat+single poles), `3ap_lossless` (3ap profiles+`Re(omega_3ap)`, `gamma=0`).

### 1.4 Observables
- **2D IPR:** for each right eigenvector `v` of `H_tot(g)` with electronic weight `w_el=sum_{r<N}|x_r|^2>=0.5`, `p_r=|x_r|^2/w_el`, `IPR=sum_r p_r^2`, averaged over the middle 50% of states by `Re(E)`. `D2_scale=-log(IPR_20/IPR_16)/log(20/16)`.
- **LDOS:** `G(E)=(E+i eta-H_tot)^(-1)`, `E=mu+i eta`, `mu=0`, `eta=0.08` (sensitivity `eta in {0.05,0.08,0.12}`); `A(E)=(G^dag-G)/(2 pi i)`; `rho_r=A_rr`; `LDOS=mean_r rho_r`, `LDOS_contrast=std(rho_r)/mean(rho_r)`, `LDOS_IPR=sum_r rho_r^2/(sum_r rho_r)^2`.
- **DC Kubo-Greenwood conductivity** (`e^2/hbar`, spinless; multiply by 2 for spin):
```
sigma_xx(mu) = (2*pi/N) Tr[ V_x A(mu) V_x A(mu) ]
V_x = i*t sum_r (c^dag_{r+x} c_r - c^dag_r c_{r+x}) = i[H,X]  (t=1)
sigma_DC = (sigma_xx + sigma_yy)/2
```
The electronic block of `G` is computed exactly from `G_el=R_el diag(1/(z-E_n)) R^{-1}_el` (no approximate biorthogonal shortcut).
- **Statistics:** paired over `S=8` phases; exact two-sided sign-flip test over all `2^8=256` sign patterns; 4000-sample paired bootstrap 95% CI (`seed 3405`).

## 2. Poles and cavity-mode diagnostics

Round-32 band `k_center=50.0`: `3ap n_found=39`, `single n_found=35`; top-8 by smallest `gamma` (full table in output §1):

| quantity | 3ap | single |
|---|---:|---:|
| mean `omega_m` | `50.140728207768` | `49.963601335086` |
| mean `gamma_m` | `0.036160347610` | `0.036360222139` |
| min / max `gamma_m` | `0.004846443113 / 0.076119634971` | `0.005539706018 / 0.065117387165` |
| `omega_m` range | `47.899089 .. 51.218072` | `47.972367 .. 51.202889` |
| detuning `omega_m-50` | `-2.100911 .. +1.218072` | `-2.027633 .. +1.202889` |

Mean `gamma` ratio `3ap/single = 0.994503` (`-0.550%`). FD Laplacian eigenvalues (`N_grid=80`):
```
closed: 49.8402 49.8402 50.1084 50.1084 50.1267 50.1267 50.3320 50.3320
3ap   : 49.6518 49.7708 49.8518 49.9783 50.1284 50.2907 50.3090 50.4343
single: 49.6510 49.7143 49.8933 49.9632 50.1780 50.2359 50.2675 50.3469
```
FD residuals: eigenvalue residual `<=1.075e-14`, orthonormality `<=2.665e-15`; top-row RMS inside/outside apertures `0.004272/0.016425` (ratio `0.260110`) for 3ap and `0.004058/0.016974` (ratio `0.239102`) for single, confirming absorbing aperture traces. Subspace principal cosines: `3ap` vs `closed` `[0.9976,0.9927,0.9654,0.8970,0.8538,0.4439,0.4127,0.1051]`; `single` vs `closed` `[0.9962,0.9877,0.9821,0.9496,0.8840,0.5743,0.3294,0.0427]`; `3ap` vs `single` `[0.9947,0.9857,0.9735,0.9191,0.8916,0.7491,0.4234,0.2158]`.
Sampled `L=20` profile IPR (uniform `1/400=0.00250`): `3ap 0.00735` (`0.00592..0.00936`), `single 0.00703` (`0.00592..0.00778`), `closed 0.00616` (`0.00585..0.00655`), `flat 0.00250`. At `L=16` (uniform `0.00390625`): `3ap 0.01047`, `single 0.01009`, `closed 0.00818`.

## 3. Mandatory audit (all PASS)

| check | value | criterion |
|---|---:|---|
| `max |H_el-H_el^dag|` | `0.000e+00` | PASS |
| `max |H_tot(gamma=0)-H_tot^dag|` | `0.000e+00` | PASS |
| `max |H_tot(gamma=0)-H_tot^T|` | `0.000e+00` | PASS |
| `max |(H_tot(gamma>0)-H_tot^dag)+i diag(0,gamma)|` | `0.000e+00` | PASS |
| Lindblad `max_{a,b}|Tr L(E_ab)|` / random rho trace | `1.110e-16 / 8.334e-17` | `<1e-14` PASS |
| Lindblad `gamma=0` Hermiticity / trace residuals | `0.000e+00 / 1.214e-17` | PASS |
| explicit `M=8` Lindblad identity (3ap / single) | `0.000e+00 / 3.009e-36` | PASS |
| clean Kubo real-space vs analytic k-space (`L=8,mu=0.5,eta=0.2`) | `0.876054738` vs `0.876054738`; rel. residual `0.000e+00`; anisotropy `1.110e-16` | PASS |
| closed FD dispersion `N=12` vs exact discrete formula | rel. residual `1.406e-15` | PASS |
| mode eigen / orthonormality residuals | `<=1.075e-14 / <=2.665e-15` | PASS |
| aperture overlap (3ap / single) | `0.283333333333 / 0.283333333333` | exact `17/60` |
| flat column norm residual / rank / offdiag | `1.033e-14 / 1 / 1.0` | PASS (rank-1 null) |
| spectral Green vs direct LU | `2.279e-15` | `<1e-12` PASS |
| `A` Hermiticity residual / min eigenvalue | `0.000e+00 / 1.323e-03` | PASS |
| passivity max `Im E` (`3ap`, `g=1`, `L=16`) | `-5.873e-08` | `<0` PASS |
| spectral sum rule `int Tr A(E)dE` (264 states) | `264.000000`; residual `8.495e-07` | `<1e-3` PASS |

## 4. Main results (`L=20` primary, `L=16` size check, `eta=0.08`, `S=8` phases)

### 4.1 2D IPR and two-size `D2_scale`

| g | IPR20 3ap | IPR20 single | IPR20 closed | IPR20 flat_3ap | D2 3ap | D2 single | D2 closed | D2 flat_3ap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.00 | 0.011500 | 0.011500 | 0.011500 | 0.011500 | 0.1718 | 0.1718 | 0.1718 | 0.1718 |
| 0.25 | 0.011380 | 0.011171 | 0.011332 | 0.011411 | 0.3288 | 0.3269 | 0.3151 | 0.1804 |
| 0.50 | 0.010701 | 0.010709 | 0.011245 | 0.011393 | 0.6628 | 0.5448 | 0.3894 | 0.1836 |
| 0.75 | 0.010346 | 0.010238 | 0.010893 | 0.011320 | 0.8037 | 0.8015 | 0.5987 | 0.2103 |
| 1.00 | 0.010091 | 0.009972 | 0.010597 | 0.011359 | 0.9032 | 0.9105 | 0.6279 | 0.1900 |
| 1.25 | 0.009891 | 0.009841 | 0.010395 | 0.011289 | 0.9716 | 0.9903 | 0.7022 | 0.2189 |
| 1.50 | 0.009735 | 0.009756 | 0.010297 | 0.011282 | 1.0550 | 1.0354 | 0.7458 | 0.2224 |

`L=16` IPR16 (3ap / single / closed / flat_3ap): `g=0.25` `0.012233/0.012006/0.012122/0.011848`; `g=0.50` `0.012397/0.012081/0.012237/0.011838`; `g=1.00` `0.012336/0.012210/0.012152/0.011819`; `g=1.50` `0.012315/0.012285/0.012116/0.011833`. `D2_scale` is near zero at `g=0` (finite-size two-size IPR ratio close to 1), so absolute values are not thermodynamic fractal dimensions; only comparisons and the strong `g` dependence are interpreted.

### 4.2 LDOS and DC Kubo conductivity

| g | LDOS 3ap | LDOS single | LDOS closed | LDOS flat_3ap | sigma 3ap ± SE | sigma single | sigma closed | sigma flat_3ap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.00 | 0.315687 | 0.315687 | 0.315687 | 0.315687 | 2.446195 ± 0.030851 | 2.446195 | 2.446195 | 2.446195 |
| 0.25 | 0.314447 | 0.313298 | 0.307458 | 0.315615 | 2.409080 ± 0.027414 | 2.380964 | 2.145890 | 2.446206 |
| 0.50 | 0.307914 | 0.305984 | 0.292967 | 0.315494 | 2.204596 ± 0.033627 | 2.161750 | 1.939039 | 2.446225 |
| 0.75 | 0.300052 | 0.299754 | 0.290212 | 0.315408 | 1.993685 ± 0.039961 | 1.992828 | 1.896188 | 2.446238 |
| 1.00 | 0.294022 | 0.295138 | 0.289423 | 0.315357 | 1.897804 ± 0.043677 | 1.915196 | 1.883024 | 2.446245 |
| 1.25 | 0.291376 | 0.293047 | 0.289099 | 0.315326 | 1.868830 ± 0.045594 | 1.900523 | 1.877472 | 2.446249 |
| 1.50 | 0.290584 | 0.292296 | 0.288936 | 0.315307 | 1.861737 ± 0.046055 | 1.900477 | 1.874623 | 2.446252 |

`LDOS_contrast` 3ap/single/closed/flat at `g=0.50`: `0.324603/0.322235/0.310272/0.329074`; at `g=1.50`: `0.318030/0.314856/0.309358/0.329381`. `LDOS_IPR` stays `0.002740..0.002772`. `sigma_xx` and `sigma_yy` agree within `0.2%` (3ap `g=1.5`: `1.855666` vs `1.867808`). `L=16` `sigma_DC` at `g=0.25/0.50/1.00/1.50`: 3ap `3.8691/3.8138/3.7012/3.7373`, single `3.8698/3.8166/3.7053/3.6946`, closed `3.8352/3.7792/3.8029/3.8101`, flat_3ap `3.8701/3.8706/3.8713/3.8715`.

### 4.3 Shifts and significance (`100*(A-B)/B`)

| g | sigma 3ap vs single | sigma 3ap vs closed | sigma 3ap vs flat_3ap | IPR20 vs single | IPR20 vs flat_3ap | IPR20 vs closed | LDOS vs flat_3ap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.25 | +1.181% | +12.265% | -1.518% | +1.869% | -0.272% | +0.420% | -0.370% |
| 0.50 | +1.982% | +13.695% | -9.878% | -0.070% | -6.068% | -4.829% | -2.403% |
| 0.75 | +0.043% | +5.142% | -18.500% | +1.051% | -8.606% | -5.026% | -4.869% |
| 1.00 | -0.908% | +0.785% | -22.420% | +1.193% | -11.165% | -4.782% | -6.765% |
| 1.25 | -1.668% | -0.460% | -23.604% | +0.507% | -12.386% | -4.854% | -7.595% |
| 1.50 | -2.038% | -0.687% | -23.894% | -0.218% | -13.717% | -5.459% | -7.841% |

Per-point significance of open-vs-closed `sigma_DC`:

| g | sigma_3ap | sigma_closed | diff | SE(diff) | rel% | 95% CI rel% | p_signflip |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.25 | 2.409080 | 2.145890 | +0.263190 | 0.055930 | +12.265% | [+7.173,+17.747]% | 0.0078 |
| 0.50 | 2.204596 | 1.939039 | +0.265556 | 0.060007 | +13.695% | [+6.897,+19.838]% | 0.0156 |
| 0.75 | 1.993685 | 1.896188 | +0.097497 | 0.052413 | +5.142% | [-0.458,+9.895]% | 0.1094 |
| 1.00 | 1.897804 | 1.883024 | +0.014780 | 0.045856 | +0.785% | [-3.976,+4.932]% | 0.7891 |
| 1.25 | 1.868830 | 1.877472 | -0.008642 | 0.042432 | -0.460% | [-4.686,+3.242]% | 0.8672 |
| 1.50 | 1.861737 | 1.874623 | -0.012886 | 0.041232 | -0.687% | [-4.980,+2.883]% | 0.8125 |

## 5. Falsification outcome

**Rule applied:** compare `3ap` against the matched-width single aperture and the flat uniform-coupling null (same complex poles); report negative honestly if shifts are `<5%` vs both controls. Every `g` is evaluated with exact paired statistics.

- **Conductance (`sigma_DC`):** max `|3ap-single| = 2.038%` (`<5%`) at all `g`; max `|3ap-flat_3ap| = 23.894%` (`>=5%`, `p=0.0078` at `g=1.50`). The literal "`<5%` vs both" test is false for `sigma_DC`, but the reason is spatial focusing relative to the flat null: `flat_3ap` and `flat_single` differ by at most `0.005%`, and the single-aperture control itself gives `single-flat_single = -22.309%`.
- **2D IPR:** max `|3ap-single| = 1.869%` (`<5%`), max `|3ap-flat_3ap| = 13.717%` (`>=5%`). Same conclusion: large spatial focusing, `<5%` 3-aperture-specific IPR change.
- **`D2_scale`:** max `|3ap-single| = 21.664%` at `g=0.50` and `|3ap-flat_3ap| = 375.430%`, so the literal any-observable rule fires at `g=0.50`. Per-phase 3ap values at `g=0.50` are `[0.5269,0.9938,0.3736,0.8629,0.3040,0.9118,0.4174,0.9120]` vs single `[0.3491,0.8611,0.2720,0.8440,0.3546,0.7412,0.1943,0.7420]` (std of paired differences `0.0917`, SE `0.0324`); the bootstrap CI is `[+9.741,+40.102]%`, and the shift is non-monotone in `g` (`+0.563%` at 0.25, `+21.664%` at 0.50, `+0.279%` at 0.75, `-0.797%` at 1.00). It is not a robust conductance switch.
- **Loss and pole spectrum:** `3ap-3ap_lossless` max `|sigma_DC| 0.189%`, `|IPR20| 0.578%`; `flat_3ap-flat_single` max `|sigma_DC| 0.005%`, `|IPR20| 0.673%` (`p=0.2344`). The 3-aperture complex pole spectrum is not an effective switching mechanism here.
- **Open-vs-closed:** conductance contrast is positive, large and raw-significant only at `g=0.25` (`+12.265%`, `p=0.0078`) and `g=0.50` (`+13.695%`, `p=0.0156`); it is null/negative at `g>=1.0` and not Bonferroni-significant. It is reproduced by the matched single aperture (`single-flat_single`), so it is a general spatial-mode/cavity-coupling effect, not a Branch-B 3-aperture signature.

**Bottom line:** H5A is **not established for the 3-aperture geometry**: there is a weak-coupling open-vs-closed conductance contrast in this reduced model (max `+13.7%` at `g=0.50`, raw `p=0.0156`, not Bonferroni-significant), a large significant spatial-focusing effect vs the uniform null (up to `-23.9%` in `sigma_DC`), and a negligible pure pole-spectrum effect (`<=0.005%` in `sigma_DC`).

## 6. Sensitivity to broadening `eta`

Full table in output §7. At `L=20`:
- `eta=0.05`: `sigma_DC` 3ap vs single max `|shift| 2.848%` (`g=1.50`), vs closed `+15.123%` (`g=0.25`) / `+14.317%` (`g=0.50`), vs flat max `-24.306%` (`g=1.50`).
- `eta=0.08` (primary): vs single max `2.038%`, vs closed `+13.695%` (`g=0.50`), vs flat `-23.894%`.
- `eta=0.12`: vs single max `+1.658%` (`g=0.50`), vs closed `+11.480%` (`g=0.50`), vs flat `-21.056%`.
The `<5%` 3-ap-vs-single conductance result and the dominance of spatial focusing are stable across the tested `eta` range.

## 7. Proved / numerical / speculative ledger

- **Proved (exact algebra).** `1/20+1/6+1/15=17/60=67/120-11/40` (asserted with `Fraction`). For real `B` and real symmetric `H_el`, `H_tot(gamma=0)` is exactly Hermitian; for `gamma>0`, `H_tot-H_tot^dag=-i diag(0,gamma)` exactly. The flat null has unit-norm identical columns (rank 1) and uses the same pole arrays verbatim. In the single-excitation+vacuum Lindblad extension `L(rho)=-i(H_tot rho-rho H_tot^dag)+sum_m gamma_m L_m rho L_m^dag` with `L_m=|vac><photon m|`, `Tr L(rho)=0` identically (verified to `1.110e-16`). For any matrix with all `Im E_n<0`, `Tr A(E)` integrates to the number of states; the clean-lattice Kubo trace formula equals the analytic `k`-space sum (residual `0.0`).
- **Numerical (finite `L`, `M=8`, `S=8`, computer-assisted).** FD mode eigenvalues/residuals (§2); all audit residuals (§3); main tables and shifts (§4-5); `eta` sensitivity (§6). Key finite-size values: `sigma_DC` 3ap/closed `+12.265%` at `g=0.25`, `+13.695%` at `g=0.50`; 3ap vs single max `2.038%`; 3ap vs flat max `23.894%`; flat_3ap vs flat_single max `0.005%`.
- **Falsified / not established / limitations.** (i) No statistically robust 3-aperture-specific conductance or 2D IPR switch; all such shifts vs matched single are `<5%` and not Bonferroni-significant. (ii) The only literal `>=5%`/`p<0.05` vs both controls is the isolated, ill-conditioned `D2_scale` at `g=0.50`. (iii) The weak-coupling open-vs-closed conductance contrast is model-dependent and not Bonferroni-significant with 8 phase samples. (iv) Cavity profiles are real finite-volume Laplacian eigenfunctions with absorbing Dirichlet apertures, not BEM resonance mode shapes; complex frequencies come from Round-32 band 50 (top-8 smallest `gamma`) paired by frequency rank. (v) `L=20/16` finite-size `D2_scale` is noisy; the `w_el>=0.5` selection includes up to 8 hybridized cavity-like right eigenvectors at `g>=0.75` (Round-33 convention). (vi) Kubo conductivity is a finite-system Kubo-Greenwood value at finite broadening `eta` (not an `eta->0` DC limit), though the clean Hermitian formula check is exact and `eta` sensitivity is reported. (vii) No gauge-invariant dipole form factors, counter-rotating terms, many-body interactions, or phonons are included; this is a reduced single-excitation model, not a first-principles material calculation. (viii) With `S=8` the exact sign-flip test has two-sided resolution `1/128=0.0078`; reported significance is raw, not multiplicity-corrected.

## 8. Reproduction and artifacts

```bash
cd ~/newmath
python3 experiments/round34_cavity_qed_2d_ldos.py \
  > experiments/output_round34_cavity_qed_2d_ldos.txt
```
Fixed parameters: `N_grid=80`, `M=8`, band `k_center=50.0`, `L in {20,16}`, `lambda=0.5`, `S=8`, `g_grid=[0,0.25,0.5,0.75,1.0,1.25,1.5]`, `mu=0`, `eta=0.08` primary, bootstrap seed `3405`. The core Hamiltonian/observables are deterministic to LAPACK roundoff; minor floating-point variation can appear at the `1e-5` relative level in IPR/`D2` (state-selection/eigenvector roundoff), while `sigma_DC` is stable to `<1e-12`. Exit code `0`, wall time `494.49 s` (script-reported `491.97 s`).
- `experiments/round34_cavity_qed_2d_ldos.py` — loader, FD mode solver, 2D sheet, Hamiltonian, observables, audit, statistics, null controls, JSON writer.
- `experiments/output_round34_cavity_qed_2d_ldos.txt` — 514 lines: poles, FD modes, audit, all tables, shifts, significance, switching contrast, verdict, `eta` sensitivity.
- `experiments/round34_cavity_qed_2d_ldos.json` — 721,372 bytes: model, pole provenance, mode diagnostics, audit, main tables, per-phase samples, shifts, significance, criteria/verdict, `eta` sensitivity, runtime.
- `round34/track5-cavity-qed-2d.md` — this report.
