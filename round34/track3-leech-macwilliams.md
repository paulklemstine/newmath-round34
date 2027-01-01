# Round 34 Track 3 — 24D Leech (Lambda24) finite-energy quantum MacWilliams LP & exact rational dual certificates

**Date:** 2027-01-01 (Round 34).
**Script:** `../experiments/pythagorean_zeta_round34_leech_macwilliams.py` (1395 lines).
**Output:** `../experiments/output_round34_leech_macwilliams.txt` (exit 0, 212 lines, script-reported 87.54 s; wall 1m29.22s).
**Environment:** Python 3.12.3; numpy 2.5.2; scipy 1.18.1 (HiGHS); numba 0.68.0; fpylll available.
**Scope:** exact symbolic checks for the d=24 (lambda=11) Gegenbauer/Laguerre basis; float64 LP (HiGHS) for `F_LP^(24)`; exact `fractions.Fraction` dual certificates at two benchmark points; radial-conditional Monte Carlo for `F_Lambda24` using the exact Fincke-Pohst Leech decoder.
`/home/raver1975/lean` is read-only and was never touched; all writes are under `/home/raver1975/newmath`.

## 0. Verdict in one box

1. **H3A — PASS.** The Round 33 radial shell LP was generalized to d=24 (`lambda=11`, `N=12` modes). Over all 20 grid points `Delta_env in {0.15,0.20,0.25,0.30}`, `sigma in {0.15,0.20,0.25,0.30,0.35}`: all 20 24D LPs return HiGHS status 0; max primal-dual gap is `5.768e-17` (unnormalized) and `9.895e-15` (normalized), both `<1e-8`; max continuous dual feasibility violation is `3.901e-17`; and `F_LP^(24) >= F_Lambda24` holds at **20/20** grid points. Minimum margin is `4.49513e-05` at `(Delta=0.15,sigma=0.15)` (`59.12` radial-MC standard errors); max `F_Lambda24` standard error over the grid is `5.444e-04`.
2. **H3B — exact rational certificates PASS.** At two benchmark points the LP multiplier `y_LP` was converted to an exact `Fraction` and dual feasibility was verified in exact rational arithmetic. Continuous dual brackets: benchmark `(0.15,0.20)` gives `F_lo=0.987627464698641`, `F_LP24=0.987627464698640`, `F_hi=0.987627464698641`; benchmark `(0.30,0.35)` gives `F_lo=F_LP24=F_hi=0.054391650822327`. Exact discrete shell dual feasibility over 2000 rational shells has **0 violations** at both points. `|F_hi-F_LP24|` is `2.22e-16` and `9.02e-17` (double rounding); adding a `1e-14` rational pad gives `F_LP24 <= F_hi+1e-14` and `F_hi+1e-14 >= F_Lambda24` at both points.
3. **H3B comparison — Lambda24 is tighter only at the lowest noise, not overall.** On the 20-point grid the 12-mode Lambda24 relative LP gap has mean `0.232689` (range `0.000045..0.588012`), while the 4-mode E8 relative gap has mean `0.102133` (range `0.001089..0.253647`). Lambda24 is tighter at only **4/20** points — precisely the four `sigma=0.15` points. The expectation that the denser 24D lattice closes the LP gap at moderate/high noise is **not supported**.
4. **Round 32 soft-syndrome E8-GKP+Steane proxy.** At the 14 Round-32 `(Delta,gamma)` points the concatenated soft-syndrome E8+Steane code has logical fidelity `1-LE_soft` that exceeds the single-block Gaussian LP bound (`eps_soft` negative at all 14 points). This is a scope boundary, not an LP violation: the LP bounds one lattice fundamental domain, not seven E8 blocks plus an outer code. The inner single-block E8 values remain below the LP bound at all 14 points.

## 1. Conventions and d=24 radial machinery

The Fourier convention is Burchards arXiv:2502.09514 Eq. (5)-(6): `f_hat(y)=(2 pi)^{-N} int_{R^{2N}} f(x)e^{-i y.x}dx`. For radial `f` and `N=12` (d=24):
\[
\hat f(y)=y^{-11}\int_0^\infty J_{11}(yr)\,r^{12}f(r)\,dr,\qquad
f(r)=e^{-a r^2}\ \Rightarrow\ \hat f(y)=\frac{e^{-y^2/(4a)}}{2^{12}a^{12}}=\frac{e^{-y^2/(4a)}}{4096\,a^{12}} .
\]
The script checks the Gaussian pair by Bessel quadrature at `(a,y)=(0.5,0.7),(1.0,2.0),(3.0,0.4)`: max absolute error `7.997e-13` (quadrature, output line 14).

**Gegenbauer (aligned with `Gegenbauer24DTower.lean`).** For d=24, `lambda=(d-2)/2=11`, the zonal coefficients are
\[
C_k^{(11)}(t)=\sum_{m=0}^{\lfloor k/2\rfloor}(-1)^m\frac{(11)_{k-m}}{m!\,(k-2m)!}(2t)^{k-2m},
\qquad (11)_{k-m}=\frac{(k-m+10)!}{10!}.
\]
The script verifies in exact `Fraction` arithmetic for `k=0..20` the Gegenbauer recurrence
\[
(k-2m)(k-2m-1)c_{k,m}+2(m+1)(2k-2m+24-4)c_{k,m+1}=0,
\]
matches `scipy.special.eval_gegenbauer(k,11,t)` with relative tolerance `1e-9`, and evaluates `C_k^(11)(1)=(22)_k/k!=C(k+21,k)`: `C_8=4292145`, `C_12=354817320`, `C_24=3773655750150` (output lines 5-9).

**Radial Laguerre eigenbasis.** With `psi_{k,s}(r)=L_k^{(11)}(r^2/s^2)e^{-r^2/(2s^2)}`, the d=24 radial Fourier transform satisfies
\[
\widehat{\psi_{k,s}}(y)=(-1)^k s^{24}\psi_{k,1/s}(y).
\]
Bessel-quadrature check for `k=0..3`, `s=1.30`, `y=0.80`: max error `2.910e-11` (output line 16). The literal directive kernel is
\[
K_{\Delta,\sigma}(r)=e^{-\Delta^2r^2}e^{-r^2/(2\sigma^2)}=e^{-\alpha r^2},\qquad \alpha=\Delta^2+\frac{1}{2\sigma^2}.
\]
The Laguerre generating function with `t=1/3` gives
\[
e^{-\alpha r^2}=\left(\frac{2}{3}\right)^{12}\sum_{k\ge0}3^{-k}\psi_{k,1/\sqrt{\alpha}}(r),
\qquad
\widehat K(y)=\left(\frac{2}{3}\right)^{12}\alpha^{-12}\sum_{k\ge0}3^{-k}(-1)^k\psi_{k,\sqrt{\alpha}}(y)
=\frac{e^{-y^2/(4\alpha)}}{4096\,\alpha^{12}}.
\]
With truncation `M=80` and `alpha in {4,5.6,12,22.3}`: max position error `7.772e-16`, max Fourier error `2.776e-24` (output lines 17-19).

**Leech theta normalization.** `Theta_Lambda24 = E4^3 - 720 Delta` gives coefficients `[1,0,196560,16773120,398034000,4629381120,34417656000]` for `n=0..6`. Poisson check `Theta(alpha)=(pi/alpha)^12 Theta(pi^2/alpha)` at `alpha=1,2,3,4` has max residual `4.657e-10` (truncated to `n<=40`; output lines 20-27).

## 2. Leech decoder and radial Voronoi extent

The script uses the Round 30/31 integer basis of `sqrt(8)*Lambda24` (LLL-reduced by fpylll), so unit-covolume `Lambda24` is `A/sqrt(8)` with `det(A)=2^36=68719476736` (exact Bareiss determinant verified, output line 33). Exact Fincke-Pohst nearest-point decoding was copied from Round 31 (`leech_decode_batch`, `nearest_lattice_z`).

- **Shell 2** (`norm^2=32` in `sqrt(8)` coordinates, `4` in unit-covolume coordinates): exact enumeration gives `196560` vectors, all with `|norm^2-32|=0`; half-shell (one of each antipodal pair) has `98280` vectors (output line 34). Midpoint decoder checks: `40/40` at `0.4*v` inside and `40/40` at `0.6*v` outside (line 35).
- **Radial extent `R(theta)`.** For any unit direction `theta`, the Voronoi cell is `{t theta : 2 x·l <= |l|^2 for all l in Lambda24}`. Initial upper bound from shell 2 is `R=sqrt(32)/max_v theta.v` over the half-shell. The script then tests `(1-1e-9)R theta` with the exact decoder; if outside, it finds the nearest nonzero lattice vector `w` by exact Fincke-Pohst enumeration and tightens `R <- |w|^2/(2 sqrt(8) theta.w)`. At convergence `(1-1e-9)R_true <= R` and `R` is a valid upper bound.
- **Result:** `N_DIR=20000`, seed `20261234`, 2 rounds, `36` outside boundary checks, all active facets from shell 3 (`norm^2=48` in `sqrt(8)` coordinates, `6` in unit-covolume coordinates), 51.15 s. `R(theta)` has min `1.104792`, max `1.375994`, mean `1.286946`, std `0.036543` (output lines 36-38). Unit-covolume Leech has inradius `1`; the known covering radius is `sqrt(2)=1.414214` (not used as an assumption).
- **Radial-conditional `F_Lambda24`.** For each direction, `P(|X|^2 <= R(theta)^2)` is exact: `gammainc(12, R(theta)^2/(2 sigma^2))`; average over directions gives `F_Lambda24` and its standard error.
- **Direct-MC cross-check** (exact decoder on Gaussian samples): at `sigma=0.20`, direct `F=0.981680 [0.981043,0.982243]` (`916/50000`, 3.4 s) vs radial `0.982314 +- 1.78e-04`; at `sigma=0.25`, direct `F=0.666150 [0.662784,0.669452]` (`6677/20000`, 6.6 s) vs radial `0.668424 +- 1.03e-03` (output lines 39-40). The intervals overlap within combined Monte Carlo error.

## 3. Generalization of the LP and conditioning

The LP is the same radial rearrangement/bathtub relaxation as Round 33, now with `N=dim/2`:
\[
\int_D e^{-\alpha|x|^2}dx \le \sum_{j=0}^{m-1}\omega_j K(r_j)g_j+\text{tail},\quad
\omega_j=V_{24}(r_{j+1})-V_{24}(r_j),\quad V_{24}(r)=\frac{\pi^{12}}{12!}r^{24},\quad
\sum_j\omega_j g_j=V,\quad 0\le g_j\le1.
\]
The continuous dual at multiplier `y in (0,1)` is
\[
D_{\rm norm}(y)=\frac{1}{(\pi/\alpha)^{12}}\left[yV+(\pi/\alpha)^{12}\left(1-y\sum_{n=0}^{11}\frac{z^n}{n!}-y\frac{z^{12}}{12!}\right)\right]
=\frac{yV\alpha^{12}}{\pi^{12}}+1-y\sum_{n=0}^{12}\frac{z^n}{n!},\quad z=-\ln y.
\]
The reported `F_LP^(24)` is `D_norm(y_LP)`; `F_ball=gammainc(12, alpha*(R_1 V^{1/24})^2)`, `R_1=(12!/pi^12)^{1/24}=1.2974952317`.

**Conditioning fix (important caveat).** In d=24 at low noise the shell objective coefficients `c_j=omega_j K(r_j)` are as small as `~1e-19`; the unscaled LP is below HiGHS absolute tolerances and returns a useless zero multiplier (`y=0`, wrong primal). The script scales the LP objective by `1/max(c_j)`, and scales the equality row by `1e6`; this reduced the primal equality residual from `~1.8e-7` to `<=1.0e-13` and the normalized primal-dual gap from `~1.6e-8` to `<=9.9e-15`. Exact rational certificate values are unaffected by this scaling.

**Aggregate LP results (output lines 107-121):** max `status=0`; max unnormalized gap `5.768e-17`; max normalized gap `9.895e-15`; max discrete dual residual `0`; max continuous dual violation `3.901e-17`; max primal volume residual `1.0e-13`; max `F_LP24 - F_ball=4.772e-07`; Round 33 d=8 cross-check `max |F_LP^(8)-recorded|=4.728e-11` over all 20 rows.

## 4. H3A grid (all 20 points)

`sigma_eff = sqrt(sigma^2 + sinh(2 Delta^2)/(4 pi))` is the Round 31/32 convention-G envelope in unit-covolume coordinates. `F_LP^(24)` is volume 1; `F_Lambda24` is the radial-conditional Voronoi mass at `sigma_eff`.

| Delta | sigma | sigma_eff | F_LP24 | F_Lambda24 | eps_gap24 | rel24 | F_LP8 | F_E8 | eps_gap8 | rel8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.15 | 0.15 | 0.1614998 | 0.9999996130 | 0.9999546617 | 4.4951e-05 | 0.000045 | 0.9998780096 | 0.9987890840 | 1.0889e-03 | 0.001089 |
| 0.15 | 0.20 | 0.2087635 | 0.9876274647 | 0.9613052732 | 2.6322e-02 | 0.026652 | 0.9759495268 | 0.9528460339 | 2.3103e-02 | 0.023673 |
| 0.15 | 0.25 | 0.2570646 | 0.6960900394 | 0.5957980513 | 1.0029e-01 | 0.144079 | 0.8149528491 | 0.7654817708 | 4.9471e-02 | 0.060704 |
| 0.15 | 0.30 | 0.3059121 | 0.2364470415 | 0.1861271227 | 5.0320e-02 | 0.212817 | 0.5527238613 | 0.5086609574 | 4.4063e-02 | 0.079720 |
| 0.15 | 0.35 | 0.3550805 | 0.0493574567 | 0.0379050838 | 1.1452e-02 | 0.232029 | 0.3284775444 | 0.3005652534 | 2.7912e-02 | 0.084975 |
| 0.20 | 0.15 | 0.1699205 | 0.9999996211 | 0.9997353511 | 2.6427e-04 | 0.000264 | 0.9998792390 | 0.9969803762 | 2.8989e-03 | 0.002899 |
| 0.20 | 0.20 | 0.2153439 | 0.9878146893 | 0.9365750887 | 5.1240e-02 | 0.051872 | 0.9761566434 | 0.9361701372 | 3.9987e-02 | 0.040963 |
| 0.20 | 0.25 | 0.2624366 | 0.6988264782 | 0.5403329946 | 1.5849e-01 | 0.226799 | 0.8162514013 | 0.7377623968 | 7.8489e-02 | 0.096158 |
| 0.20 | 0.30 | 0.3104400 | 0.2395410991 | 0.1628532881 | 7.6688e-02 | 0.320145 | 0.5551704122 | 0.4863636548 | 6.8807e-02 | 0.123938 |
| 0.20 | 0.35 | 0.3589888 | 0.0506308369 | 0.0330720149 | 1.7559e-02 | 0.346801 | 0.3312348529 | 0.2874425375 | 4.3792e-02 | 0.132209 |
| 0.25 | 0.15 | 0.1802030 | 0.9999996312 | 0.9984660810 | 1.5336e-03 | 0.001534 | 0.9998808016 | 0.9923449766 | 7.5358e-03 | 0.007537 |
| 0.25 | 0.20 | 0.2235467 | 0.9880515567 | 0.8932606279 | 9.4791e-02 | 0.095937 | 0.9764204756 | 0.9110092932 | 6.5411e-02 | 0.066991 |
| 0.25 | 0.25 | 0.2692083 | 0.7023219471 | 0.4719942135 | 2.3033e-01 | 0.327952 | 0.8179098013 | 0.7019945481 | 1.1592e-01 | 0.141721 |
| 0.25 | 0.30 | 0.3161852 | 0.2435420669 | 0.1368240014 | 1.0672e-01 | 0.438192 | 0.5583056928 | 0.4588828196 | 9.9423e-02 | 0.178080 |
| 0.25 | 0.35 | 0.3639686 | 0.0523007248 | 0.0277578916 | 2.4543e-02 | 0.469264 | 0.3347816207 | 0.2714396154 | 6.3342e-02 | 0.189204 |
| 0.30 | 0.15 | 0.1920974 | 0.9999996433 | 0.9924415420 | 7.5581e-03 | 0.007558 | 0.9998826845 | 0.9816701413 | 1.8213e-02 | 0.018215 |
| 0.30 | 0.20 | 0.2332411 | 0.9883352740 | 0.8240035338 | 1.6433e-01 | 0.166271 | 0.9767392112 | 0.8752906728 | 1.0145e-01 | 0.103865 |
| 0.30 | 0.25 | 0.2773111 | 0.7065604149 | 0.3948772108 | 3.1168e-01 | 0.441127 | 0.8199204060 | 0.6585569300 | 1.6136e-01 | 0.196804 |
| 0.30 | 0.30 | 0.3231121 | 0.2484647377 | 0.1102132137 | 1.3825e-01 | 0.556423 | 0.5621212285 | 0.4270579749 | 1.3506e-01 | 0.240274 |
| 0.30 | 0.35 | 0.3700019 | 0.0543916508 | 0.0224086992 | 3.1983e-02 | 0.588012 | 0.3391189417 | 0.2531023285 | 8.6017e-02 | 0.253647 |

(The last row's `F_E8` is `0.2531023285`; all table values are printed verbatim in output lines 63-82, and full per-point LP certificates are output lines 86-105.)

**H3A falsification checks (output lines 107-121):**
- `min status=0` (volume 1 and volume 8); **PASS**.
- max primal-dual gap `5.768e-17` (unnormalized), `9.895e-15` (normalized), both `<1e-8`; **PASS**.
- `F_LP24 >= F_Lambda24`: 20/20, min margin `4.49513e-05`; **PASS**.
- Literal-kernel comparison at `sigma_prime`: min margin `1.7062e-06 >= 0`; **PASS**.
- Volume-8 (K=2 covolume) comparison: min margin `1.2686e-06 >= 0`; **PASS**.

## 5. H3B — Exact rational dual certificates

Two benchmark points were taken: `(Delta,sigma)=(0.15,0.20)` and `(0.30,0.35)`. For each, `alpha=Delta^2+1/(2 sigma^2)` is an exact `Fraction`, and the floating LP multiplier `y_LP` is converted by `Fraction(y_LP)` (exact binary value, no decimal rounding).

**Exact continuous dual certificate.** With `y=y_LP`, `z=-ln y`, the exact dual value is
\[
D_{\rm norm}(y)=\frac{yV\alpha^{12}}{\pi^{12}}+1-y\sum_{n=0}^{12}\frac{z^n}{n!},
\]
using `gammainc(12,z)=1-e^{-z}\sum_{n=0}^{11}z^n/n!` and `e^{-z}=y`.
The script computes rigorous rational brackets for `pi` (Machin formula, 50 alternating terms each, then outward rounding to denominator `10^30`) and `ln y` (range reduction `y=2^e r`, `r in [1,2)`, `ln r=2 atanh((r-1)/(r+1))` with exact positive tail bound), then evaluates the polynomial in exact `Fraction` interval arithmetic. Dual feasibility is the pointwise identity `lambda(r)=max(K(r)-y,0)>=0`, `lambda(r)+y>=K(r)` for all `r>=0`, with `y>0` checked exactly.

**Exact discrete shell dual feasibility.** On `m=2000` uniform rational shells `r_j=j Rmax/2000` the script uses `U_j=1/S_24(x_j)`, `S_24(x)=sum_{n=0}^{24}x^n/n!`, which is a certified rational upper bound for `exp(-x)` because `e^x>=S_24(x)`. For `z_j=max(U_j-y,0)` it checks `y+z_j-U_j>=0`, `z_j>=0` and `U_j>=0` for every shell in exact `Fraction` arithmetic, then evaluates a weak-duality upper bound. The shell certificate is intentionally reported separately because its left-endpoint discretization makes it looser than the continuous dual certificate.

| benchmark `(Delta,sigma)` | y_frac | F_lo | F_LP24 | F_hi | `|F_hi-F_LP24|` | shell violations | F_shell_upper |
|---|---:|---:|---:|---:|---:|---:|---:|
| (0.15,0.20) | `423299135319721/604462909807314587353088` | 0.987627464698641 | 0.987627464698640 | 0.987627464698641 | 2.22e-16 | 0 | 1.007858027883 |
| (0.30,0.35) | `8224175597869415/9223372036854775808` | 0.054391650822327 | 0.054391650822327 | 0.054391650822327 | 9.02e-17 | 0 | 0.054749154318 |

Full exact numerator/denominator strings are in output lines 134-148 (benchmark 1) and 154-168 (benchmark 2). Both shell certificates have `min(y+z_j-U_j)=0` and `tail_zero_cert=True`.

## 6. H3B — Relative gaps: Lambda24 vs E8 vs Round 32 soft-syndrome E8+Steane

**Grid comparison (same literal kernel `alpha` for d=24 and d=8).**
- `rel_gap24 = (F_LP24 - F_Lambda24)/F_LP24`: range `[0.000045, 0.588012]`, mean `0.232689`.
- `rel_gap8 = (F_LP8 - F_E8)/F_LP8`: range `[0.001089, 0.253647]`, mean `0.102133`.
- `rel_gap24 < rel_gap8` at **4/20** points, exactly `sigma=0.15` for all four `Delta`.
- `log10(rel_gap8/rel_gap24)`: min `-0.436`, max `1.384`, mean `-0.084` (positive means Lambda24 tighter).

**Round 32 Steane proxy.** Round 32 used base noise `sigma0=0.25` plus envelope and loss: `sigma_eff = sqrt(0.25^2 + sinh(2 Delta^2)/4 + cosh^2(Delta^2) gamma/(2(1-gamma)))/sqrt(pi)`. To compare, the script evaluates the pure Gaussian d=8 and d=24 LP bounds at those 14 `sigma_eff` values (`alpha=1/(2 sigma_eff^2)`), and parses `P_inner(E8)` (table (i)) and `LE_ANY(soft)` (table (iii)) from `output_round32_gkp_siegel.txt`. Selected rows (full 14 rows in output lines 188-201):

| Delta | gamma | sigma_eff | F_LP8_G | F_inner8 | rel_inner | F_soft_St | rel_soft | F_LP24_G | F_Leech | rel24 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.20 | 0.02 | 0.1718156 | 0.99758651 | 0.99641430 | 0.001175 | 0.99994000 | -0.002359 | 0.99983421 | 0.99962285 | 0.000211 |
| 0.20 | 0.14 | 0.2285121 | 0.90400224 | 0.89337000 | 0.011761 | 0.95676000 | -0.058360 | 0.87884490 | 0.86013236 | 0.021292 |
| 0.25 | 0.02 | 0.1820116 | 0.99352882 | 0.99128570 | 0.002258 | 0.99982000 | -0.006332 | 0.99888694 | 0.99799021 | 0.000898 |
| 0.25 | 0.14 | 0.2363848 | 0.87395189 | 0.86197000 | 0.013710 | 0.93249000 | -0.066981 | 0.81945997 | 0.79773764 | 0.026508 |

**Interpretation and caveat.** For the single inner E8 block, `F_inner8 <= F_LP8_G` at all 14 points (positive inner gap). The concatenated soft-syndrome E8+Steane code has smaller logical failure than the single-block Gaussian LP allows (negative `eps_soft` at all 14 points), because the outer Steane code adds syndrome information and uses seven E8 blocks; the single-block lattice LP is not an upper bound for that concatenated code. On the same `sigma_eff` grid, the pure Gaussian Lambda24 relative gap is smaller than the inner E8 relative gap only at the lowest noise points and exceeds it by `gamma=0.14` (e.g. `0.0265` vs `0.0137` at Delta=0.25). This is consistent with the grid: higher-dimensional Leech Voronoi cells are less spherical relative to the volume-1 ball at higher noise, even though they have much larger coding distance.

## 7. Falsification summary

1. **H3A LP status and primal-dual gap:** **PASS** (all 20 status 0; max gap `5.768e-17` unnormalized, `9.895e-15` normalized; both `<1e-8`).
2. **H3A exact separation `F_LP^(24) >= F_Lambda24`:** **PASS** at all 20 grid points, min margin `4.49513e-05`, also PASS for literal `sigma_prime` (`min 1.7062e-06`) and volume 8 (`min 1.2686e-06`). No normalization or Fourier-constant bug: d=8 LP reproduces Round 33 to `4.728e-11`, and the d=24 Gaussian/Laguerre/Leech-theta checks all agree to their stated numerical precisions.
3. **H3B exact rational dual feasibility:** **PASS** (0 violations on 2000 shells at both benchmark points; exact continuous brackets contain `F_LP24` up to `<=2.22e-16` double rounding, padded check True at both).
4. **H3B hypothesis that the denser 24D Leech gap closes more than E8:** **FALSIFIED** on the full grid (Lambda24 tighter at only 4/20 points, all at `sigma=0.15`; mean relative gap larger `0.2327` vs `0.1021`).
5. **Round 32 Steane comparison:** the negative soft-syndrome gap is explicitly flagged as a scope boundary, not a violation of the single-block LP.

## 8. Proved/exact, numerical, falsified, and open

**Exact / symbolic.**
- Gegenbauer `C_k^(11)` coefficients, recurrence, and `C_k(1)=C(k+21,k)` for `k=0..20` (exact `Fraction`).
- Radial Laguerre expansion coefficient `(2/3)^12` and Fourier eigenrelation `(-1)^k s^24`; analytic Gaussian FT `e^{-y^2/(4a)}/(4096 a^12)`.
- Leech determinant `det(sqrt(8)Lambda24)=2^36` (exact Bareiss), shell-2 count `196560`.
- Exact rational dual certificates: rational `pi` bracket by Machin; rational `ln y` bracket by atanh with exact tail; exact `Fraction` polynomial evaluation; exact shell feasibility `y+z_j-U_j>=0` and `z_j>=0` on 2000 shells.
- Weak duality/rearrangement inequality `int_D K <= yV + int max(K-y,0)` for any measurable `D` of volume `V` and any `y>0`.

**Numerical only.**
- HiGHS LPs (float64) for 20 grid points (plus volume-8 and d=8 cross-checks); solver tolerances are visible in the primal volume residual `<=1.0e-13` and continuous dual violation `3.901e-17`.
- `F_Lambda24` from `N_DIR=20000` fixed-seed unit directions with exact radial conditioning; max SE `5.444e-04`; direct-MC cross-checks at `sigma=0.20` and `0.25` use `50000` and `20000` samples.
- `F_E8` from `N_DIR_E8=2,000,000` directions with the Round 33 seed; the d=8 LP matches recorded Round 33 values to `4.728e-11`.
- Bessel quadrature checks and theta-series truncation residual (`4.657e-10` at `alpha=1`, `n<=40`).

**Falsified / negative.**
- Higher-dimensional Leech does **not** uniformly tighten the finite-energy LP gap: it is tighter only at `sigma=0.15`; at larger noise its relative gap is up to `0.588` vs E8's `0.254` max.
- The soft-syndrome E8+Steane concatenated code exceeds the single-block Gaussian LP bound; this is outside the LP's lattice-fundamental-domain scope.

**Open / honest caveats.**
- The LP is a radial rearrangement relaxation of the full Burchards MacWilliams positivity cone; it uses the MacWilliams covolume normalization and not the full two-point weight-enumerator cone. It is an upper bound for lattice/fundamental-domain decoders, not a general non-lattice bosonic code bound.
- `F_Lambda24` is Monte Carlo in the Round 31/32 Gaussian-width model, not a full finite-energy QEC simulation; the radial cutting plane verifies membership at `(1-1e-9)R`, so radial direction error is `<=1e-9` relative while statistical error is reported separately.
- The 24D LP requires objective and row scaling; without it, HiGHS absolute tolerances make the low-noise LP return a zero multiplier. The scaling changes neither the mathematical LP nor the exact certificates.
- The Round 32 Steane proxy uses published Round 32 Monte Carlo rates at a different `sigma_eff` convention (`sigma0=0.25` plus loss) than the H3A grid; the comparison is indicative and its model caveats (Round 32 §8) remain.

## 9. Output map and reproduction

`experiments/output_round34_leech_macwilliams.txt` (212 lines):
- lines 1-27: d=24 Gegenbauer/Laguerre/Fourier and Leech theta/Poisson checks;
- lines 29-40: Leech basis/determinant, shell-2 count, decoder midpoint tests, cutting-plane radial extent, direct-vs-radial MC;
- lines 43-46: generalized LP self-tests (d=8 and d=24);
- lines 49-82: H3A/H3B 20-point grid table;
- lines 84-105: per-point 24D LP certificates (status, `y_LP`, `F_ball`, gaps, feasibility);
- lines 107-121: H3A aggregate/falsification checks and Round 33 cross-check;
- lines 123-169: exact rational `pi` bracket and two benchmark certificates (including full rational strings);
- lines 171-202: H3B gap summary and Round 32 soft-syndrome E8+Steane proxy table;
- lines 204-212: summary and runtime.

Script map: `gegenbauer_coeffs_Fraction` (line 102), `radial_fourier_gaussian_check` (181), `psi_lag`/`psi_lag_hat` (207/212), `kernel_laguerre_r`/`kernel_laguerre_FT` (229/240), `leech_decode_batch` (414), `nearest_lattice_z` (523), `enumerate_shell_z` (590), `compute_R_directions` (669), `F_leech_from_R` (732), `solve_shell_lp` (776), `F_e8_from_dirs` (886), grid loop (900-1022), `atan_bounds`/`pi_bounds`/`log_bounds`/`poly_le_12` (1030-1118), `exact_dual_certificate` (1120).

Reproduce:
```bash
cd ~/newmath
python3 experiments/pythagorean_zeta_round34_leech_macwilliams.py \
  > experiments/output_round34_leech_macwilliams.txt
```
Exit code 0; script-reported runtime 87.54 s (wall 1m29.22s). No files outside `~/newmath` were written; `/home/raver1975/lean` remained read-only.
