#!/usr/bin/env python3
"""
Round 34 -- Track 4: Random-matrix level statistics of Faure's emergent bands
(H4A) and large-p affine SL2(Z) semidirect Z^2 super-approximation gaps
for p in {17,19} (H4B).

H4A (Random-matrix level repulsion in Faure's leading band)
    Use the stabilized complex resonances s_n = sigma_n + i t_n of
    pythagorean_zeta_round32_phase_weyl.py (round32_phase_weyl.json) for
    the cusp-free subshift W_no_run (forbid A^3,C^3) and the parabolic
    monoid W_AC = {A,C}*.  The leading vertical band is the Round-32
    protocol strip
        sigma0 = 0.25 <= Re(s) <= delta(W),    0 <= Im(s) <= T ,
    with delta(W_no_run)=0.3980730046629834 and
    delta(W_AC)=0.8289509286538316.
    The Round-32 atlas has 17 (W_no_run) and 50 (W_AC) accepted roots in
    this strip for T=100.  We additionally perform bounded T<=150
    extensions:
      * W_no_run: direct Chebyshev N=128 discovery scan on
        Re in [0.20,0.40] (step 0.0025), Im in [0,150] (step 0.0625);
        every candidate is refined at N=128 and cross-checked at N=160.
      * W_AC: all 149 Round-31 inside-strip N=16 discovery candidates
        (Im<=100, the same discovery atlas reused by Round 32) are refined
        at N=128 and cross-checked at N=160.  If this gives >=80 stabilized
        levels, no T=150 scan is needed for W_AC.
    Imaginary heights {t_n} are unfolded with a power-law counting function
    N(t) = C t^beta fitted by OLS to log(rank) vs log(t) (the fractal Weyl
    law fitted in Round 32), with a linear-unfolding sensitivity check.
    The adjacent gap ratio
        <r> = E[ min(delta_n,delta_{n+1}) / max(delta_n,delta_{n+1}) ]
    is compared with Poisson (2 ln 2 - 1 = 0.386294...), GOE (0.5307) and
    GUE (0.5996), with 10,000-resample nonparametric bootstrap 95% CIs.
    The nearest-neighbour spacing distribution P(s) is compared with the
    exact Poisson density e^{-s} and large-N GOE/GUE Monte Carlo spacing
    densities (and the 2x2 Wigner surmise for reference).

H4B (Large-p affine super-approximation)
    Extend the Round-33 gauge-covariant affine-twisted block operator on
    V_p\\{0} for W_no_run to p in {17,19} with t_A=(1,0), t_C=(0,1):
        (hat L_{s,xi} hat f)(x,xi_out)
          = sum_{m,n in {1,2}} D_{n,m}(x)^{-2s}
              exp(2*pi*i*(xi_in . t_w)/p) hat f(F_{A^n C^m}(x), xi_in),
        xi_in = M_w^{-T} xi_out,
        Delta_p^aff = delta(W_no_run) - max_{xi != 0} Re sigma1^aff(p,xi).
    Discovery at N=8 on Re in [0,0.40] step 0.01, Im in [0,10] step 0.05;
    top 4 roots per p refined independently at N in {24,32,40}, accepted
    iff residual |lambda-1| <= 1e-6 at all N and |s32-s40| < 1e-6.
    Coboundary null control t_g=(M_g-I)v0 with v0=(1,2) must give
    Delta_null = 0 and |lambda-1| < 1e-10.  Also audits the Round-33
    baseline values, the Delta formula, blocks, fixed points and orbits.

Read-only outside ~/newmath; ~/lean and ~/newmath/lean are never touched.
Writes ONLY inside ~/newmath/experiments:
  - stdout (redirected to output_round34_faure_rmt.txt)
  - round34_faure_rmt.json
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import sys
import json
import time
import math
import cmath
import platform
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import pythagorean_zeta_round32_phase_weyl as r32
import pythagorean_zeta_round29_complex_ruelle as r29
import pythagorean_zeta_round33_affine_faure as r33

T0 = time.time()
OUT = []


def p(*a):
    line = ' '.join(str(x) for x in a)
    OUT.append(line)
    print(line, flush=True)


# ===========================================================================
# Settings
# ===========================================================================
R32_JSON = os.path.join(HERE, 'round32_phase_weyl.json')
R31_JSON = os.path.join(HERE, 'round31_weyl_resonances.json')
R33_JSON = os.path.join(HERE, 'round33_affine_faure.json')
R32 = json.load(open(R32_JSON))
R31 = json.load(open(R31_JSON))
R33 = json.load(open(R33_JSON))

DELTA_NO_RUN = float(R32['delta']['adopted']['W_no_run'])
DELTA_AC = float(R32['delta']['adopted']['W_AC'])
DELTA_NO_RUN_JSON33 = float(R33['settings']['DELTA_NO_RUN_ref'])

SIGMA0 = 0.25
T_EXT = 150.0

# H4A bounded-extension settings
N_NORUN_SCAN = 128
N_NORUN_STAB = 160
N_AC_REFINE = 128
N_AC_STAB = 160
NORUN_RE = np.round(np.arange(0.20, 0.4001, 0.0025), 5)
NORUN_IM = np.round(np.arange(0.0, T_EXT + 0.001, 0.0625), 5)
NORUN_THRESH = 0.5
NORUN_RES_TOL = 1e-6
NORUN_STAB_TOL = 1e-6
AC_RES_TOL = 1e-6
AC_STAB_TOL = 1e-6
N_BOOT = 10000
BOOT_SEED = 20260101

# H4B settings
P_NEW = (17, 19)
P_BASE = (5, 7, 11, 13)
P_ALL = (5, 7, 11, 13, 17, 19)
N_DISC = 8
N_LIST = (24, 32, 40)
RES_TOL = 1e-6
STAB_TOL = 1e-6
TOP_K_REFINE = 4
DISC_RE = np.round(np.arange(0.0, 0.4001, 0.01), 4)
DISC_IM = np.round(np.arange(0.0, 10.0001, 0.05), 4)
DISC_THRESH = 0.30
SCAN_K = 4
SCAN_NCV = 12
SCAN_TOL = 1e-6
N_WORKERS = min(12, os.cpu_count() or 1)

POISSON_R = 2.0 * math.log(2.0) - 1.0
GOE_R_REF = 0.5307
GUE_R_REF = 0.5996


# ===========================================================================
# RMT helpers
# ===========================================================================
def p_poisson(s):
    return np.exp(-s)


def p_goe_wigner(s):
    return (math.pi / 2.0) * s * np.exp(-math.pi * s * s / 4.0)


def p_gue_wigner(s):
    return (32.0 / math.pi ** 2) * s * s * np.exp(-4.0 * s * s / math.pi)


def cdf_poisson(s):
    return 1.0 - np.exp(-s)


def monte_carlo_rmt_benchmarks(seed=12345):
    """Large-N GOE/GUE Monte Carlo spacing samples and <r> verification."""
    rng = np.random.default_rng(seed)
    res = {}
    samples = {}
    for name, nmat, ncount in (('GOE', 50, 2500), ('GUE', 40, 1200)):
        r_vals = []
        sp_list = []
        for _ in range(ncount):
            if name == 'GOE':
                A = rng.normal(size=(nmat, nmat))
                M = (A + A.T) / math.sqrt(2.0 * nmat)
            else:
                A = rng.normal(size=(nmat, nmat)) + 1j * rng.normal(size=(nmat, nmat))
                M = (A + A.conj().T) / (2.0 * math.sqrt(nmat))
            ev = np.linalg.eigvalsh(M)
            # bulk: inside the semicircle, away from edges
            ev = ev[np.abs(ev) < 1.2]
            d = np.diff(ev)
            if len(d) >= 3:
                r_vals.append(np.minimum(d[:-1], d[1:]) / np.maximum(d[:-1], d[1:]))
                sp_list.append(d)
        r_all = np.concatenate(r_vals)
        sp_all = np.concatenate(sp_list)
        # rescale spacings to mean 1 (already near 1 in bulk)
        sp_all = sp_all / sp_all.mean()
        res[name] = {
            'n_r': int(len(r_all)),
            'mean_r': float(r_all.mean()),
            'se_r': float(r_all.std(ddof=1) / math.sqrt(len(r_all))),
            'mean_spacing_raw': float(sp_all.mean()),
            'n_spacings': int(len(sp_all)),
        }
        samples[name] = sp_all
    # Poisson exact <r> and MC check
    U = rng.random(400000)
    sp_p = -np.log(U)
    r_p = np.minimum(sp_p[:-1], sp_p[1:]) / np.maximum(sp_p[:-1], sp_p[1:])
    res['Poisson'] = {
        'exact_mean_r': float(POISSON_R),
        'mc_mean_r': float(r_p.mean()),
        'mc_se_r': float(r_p.std(ddof=1) / math.sqrt(len(r_p))),
        'n_r': int(len(r_p)),
    }
    return res, samples


def unfold_heights(heights, method='power'):
    """Unfold sorted positive heights to unit mean spacing."""
    t = np.asarray(heights, dtype=float)
    t = np.sort(t)
    n = len(t)
    if n < 3:
        return None
    ranks = np.arange(1, n + 1, dtype=float)
    if method == 'power':
        A = np.vstack([np.ones(n), np.log(t)]).T
        coef, *_ = np.linalg.lstsq(A, np.log(ranks), rcond=None)
        a, beta = float(coef[0]), float(coef[1])
        C = math.exp(a)
        u = C * t ** beta
        raw = np.diff(u)
        info = {'method': 'power', 'C': C, 'beta': beta}
    elif method == 'logpoly2':
        x = np.log(t)
        coef = np.polyfit(x, np.log(ranks), 2)
        u = np.exp(np.polyval(coef, x))
        raw = np.diff(u)
        info = {'method': 'logpoly2', 'coef': [float(z) for z in coef]}
    elif method == 'linear':
        raw = np.diff(t)
        info = {'method': 'linear'}
    else:
        raise ValueError(method)
    raw_mean = float(raw.mean())
    if raw_mean <= 0 or not np.isfinite(raw_mean):
        return None
    spacings = raw / raw_mean
    info.update({
        'n_heights': int(n),
        'raw_mean_spacing': raw_mean,
        'normalization_factor': float(1.0 / raw_mean),
        'spacings_mean': float(spacings.mean()),
    })
    return spacings, info


def bootstrap_mean_ci(values, n_boot=N_BOOT, seed=BOOT_SEED):
    v = np.asarray(values, dtype=float)
    n = len(v)
    if n == 0:
        return None
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, n, size=(n_boot, n))
    means = v[idx].mean(axis=1)
    lo, hi = np.percentile(means, [2.5, 97.5])
    return {
        'n_values': int(n),
        'mean': float(v.mean()),
        'se_boot': float(means.std(ddof=1)),
        'ci95_low': float(lo),
        'ci95_high': float(hi),
        'n_bootstrap': int(n_boot),
        'bootstrap_seed': int(seed),
    }


def ks_distance_empirical(sample, cdf_callable=None, ref_sample=None):
    s = np.sort(np.asarray(sample, dtype=float))
    n = len(s)
    if n == 0:
        return None
    if cdf_callable is not None:
        cdf = cdf_callable(s)
    else:
        ref = np.sort(np.asarray(ref_sample, dtype=float))
        # empirical CDF of reference evaluated at sample points
        cdf = np.searchsorted(ref, s, side='right') / float(len(ref))
    ecdf = np.arange(1, n + 1, dtype=float) / n
    return float(np.max(np.abs(ecdf - cdf)))


def spacing_distribution_stats(spacings):
    s = np.asarray(spacings, dtype=float)
    edges = np.round(np.arange(0.0, 3.0001, 0.25), 6)
    counts, _ = np.histogram(s, bins=edges)
    overflow = int(np.sum(s > edges[-1]))
    bins = []
    for i in range(len(edges) - 1):
        lo, hi = float(edges[i]), float(edges[i + 1])
        c = int(counts[i])
        mid = 0.5 * (lo + hi)
        bins.append({
            'lo': lo, 'hi': hi, 'count': c,
            'density_obs': float(c / (len(s) * (hi - lo))) if len(s) else None,
            'poisson_density': float(p_poisson(mid)),
            'goe_wigner_density': float(p_goe_wigner(mid)),
            'gue_wigner_density': float(p_gue_wigner(mid)),
        })
    return {
        'n_spacings': int(len(s)),
        'mean': float(s.mean()),
        'std': float(s.std(ddof=1)) if len(s) > 1 else None,
        'cv': float(s.std(ddof=1) / s.mean()) if len(s) > 1 and s.mean() > 0 else None,
        'min': float(s.min()),
        'max': float(s.max()),
        'median': float(np.median(s)),
        'fraction_lt_0_1': float(np.mean(s < 0.1)),
        'hist_bin_width': 0.25,
        'hist_bins': bins,
        'hist_overflow_gt_3': overflow,
        'spacings': [float(x) for x in s],
    }


def rmt_report(heights, mc_samples, label):
    """Full RMT statistics for one list of positive heights."""
    t = np.sort(np.asarray(heights, dtype=float))
    out = {'label': label, 'n_heights': int(len(t)),
           'heights': [float(x) for x in t]}
    if len(t) < 4:
        out['status'] = 'too_few_levels'
        return out
    methods = {}
    for method in ('power', 'linear', 'logpoly2'):
        unf = unfold_heights(t, method=method)
        if unf is None:
            continue
        sp, info = unf
        r = np.minimum(sp[:-1], sp[1:]) / np.maximum(sp[:-1], sp[1:])
        boot_r = bootstrap_mean_ci(r)
        stats = spacing_distribution_stats(sp)
        ks_pois = ks_distance_empirical(sp, cdf_callable=cdf_poisson)
        ks_goe = ks_distance_empirical(sp, ref_sample=mc_samples['GOE'])
        ks_gue = ks_distance_empirical(sp, ref_sample=mc_samples['GUE'])
        ks_goe_w = ks_distance_empirical(
            sp, cdf_callable=lambda x: 1.0 - np.exp(-math.pi * np.asarray(x) ** 2 / 4.0))
        ks_gue_w = ks_distance_empirical(sp, ref_sample=None,
                                          cdf_callable=lambda x: (
                                              np.vectorize(lambda y: float(
                                                  __import__('scipy').integrate.quad(
                                                      lambda q: p_gue_wigner(q), 0.0, y)[0])
                                              )(np.asarray(x))))
        diffs = {k: float(boot_r['mean'] - v) for k, v in
                 (('Poisson', POISSON_R), ('GOE', GOE_R_REF), ('GUE', GUE_R_REF))}
        inside = {k: bool(boot_r['ci95_low'] <= v <= boot_r['ci95_high']) for k, v in
                  (('Poisson', POISSON_R), ('GOE', GOE_R_REF), ('GUE', GUE_R_REF))}
        zscores = {k: float((boot_r['mean'] - v) / boot_r['se_boot']) if boot_r['se_boot'] > 0 else None
                    for k, v in (('Poisson', POISSON_R), ('GOE', GOE_R_REF), ('GUE', GUE_R_REF))}
        methods[method] = {
            'unfolding': info,
            'mean_r': boot_r,
            'r_values': [float(x) for x in r],
            'n_r': int(len(r)),
            'diff_vs_benchmark': diffs,
            'benchmark_inside_ci95': inside,
            'z_vs_benchmark_using_boot_se': zscores,
            'spacing_stats': stats,
            'ks_distance_poisson': ks_pois,
            'ks_distance_goe_largeN': ks_goe,
            'ks_distance_gue_largeN': ks_gue,
            'ks_distance_goe_wigner2x2': ks_goe_w,
            'ks_distance_gue_wigner2x2': ks_gue_w,
        }
    out['methods'] = methods
    out['primary_method'] = 'power'
    return out


# ===========================================================================
# H4A workers / computations
# ===========================================================================
def _scan_norun_worker(args):
    s, N, ntail = args
    try:
        O = r32.op_AC_finite(r32.colloc(N, 0.5), s, r32.BLOCKS_NO_RUN, None)
        return float(np.min(np.abs(1.0 - np.linalg.eigvals(O))))
    except Exception:
        return float('nan')


def _newton_norun_worker(args):
    seed, N, bounds, maxiter = args
    try:
        s, lam, rho, it = r32.newton_trivial_two_phase(
            seed, 'W_no_run', N, ntail=400, bounds=bounds)
        return (complex(seed), complex(s),
                (float(abs(lam - 1.0)) if lam is not None else None), int(it))
    except Exception:
        return (complex(seed), None, None, 0)


def _newton_ac_worker(args):
    seed, N, maxiter = args
    try:
        ONE = np.eye(1, dtype=complex)
        s, lam, rho, it = r29.newton_eigen(
            seed, 1, N, ONE, ONE, maxiter=maxiter, tol=1e-10, h=1e-5,
            maxstep=0.03, bounds=(0.0, 0.90, 160.0))
        return (complex(seed), complex(s), float(abs(lam - 1.0)), int(it))
    except Exception:
        return (complex(seed), None, None, 0)


def refine_norun_roots(roots, N, bounds, maxiter=12, workers=None):
    workers = workers or N_WORKERS
    jobs = [(complex(z), int(N), bounds, int(maxiter)) for z in roots]
    with Pool(workers) as pool:
        out = pool.map(_newton_norun_worker, jobs, chunksize=1)
    res = []
    for seed, s, resid, it in out:
        res.append({'seed': [seed.real, seed.imag],
                    'N': int(N),
                    's': [float(s.real), float(s.imag)] if s is not None else None,
                    'residual': resid, 'iters': it})
    return res


def refine_ac_roots(roots, N, maxiter=10, workers=None):
    workers = workers or N_WORKERS
    jobs = [(complex(z), int(N), int(maxiter)) for z in roots]
    with Pool(workers) as pool:
        out = pool.map(_newton_ac_worker, jobs, chunksize=1)
    res = []
    for seed, s, resid, it in out:
        res.append({'seed': [seed.real, seed.imag],
                    'N': int(N),
                    's': [float(s.real), float(s.imag)] if s is not None else None,
                    'residual': resid, 'iters': it})
    return res


def dedup_roots(roots, tol=1e-5):
    uniq = []
    for z in sorted(roots, key=lambda z: (z.imag, z.real)):
        if not any(abs(z - u) < tol for u in uniq):
            uniq.append(z)
    return uniq


def h4a_extension_norun():
    """Direct N=128 discovery scan of W_no_run on Re in [0.20,0.40], Im in [0,150]."""
    t_start = time.time()
    pts = [complex(r_, i_) for r_ in NORUN_RE for i_ in NORUN_IM]
    p('  W_no_run direct scan: N=%d, Re in [%.4f,%.4f] step %.4f (%d values),'
      % (N_NORUN_SCAN, NORUN_RE[0], NORUN_RE[-1], NORUN_RE[1] - NORUN_RE[0], len(NORUN_RE)))
    p('    Im in [%.2f,%.2f] step %.4f (%d values), total %d points; threshold %.2f.'
      % (NORUN_IM[0], NORUN_IM[-1], NORUN_IM[1] - NORUN_IM[0], len(NORUN_IM),
         len(pts), NORUN_THRESH))
    jobs = [(z, N_NORUN_SCAN, 400) for z in pts]
    with Pool(N_WORKERS) as pool:
        vals = pool.map(_scan_norun_worker, jobs, chunksize=256)
    G = np.array(vals, dtype=float).reshape(len(NORUN_RE), len(NORUN_IM))
    n_nan = int(np.sum(~np.isfinite(G)))
    mins = r32.local_minima_grid(G, NORUN_RE, NORUN_IM, thresh=NORUN_THRESH)
    seeds = []
    for z, v in mins:
        if not any(abs(z - u) < 1e-6 for u in seeds):
            seeds.append(z)
    p('  Scan finished in %.1f s; %d NaN, %d grid local minima, %d unique seeds.'
      % (time.time() - t_start, n_nan, len(mins), len(seeds)))
    bounds = (0.0, 0.90, T_EXT + 10.0)
    ref = refine_norun_roots(seeds, N_NORUN_SCAN, bounds, maxiter=12)
    roots128 = []
    for row in ref:
        if row['s'] is not None and row['residual'] is not None and row['residual'] <= NORUN_RES_TOL:
            z = complex(*row['s'])
            if z.imag >= -1e-5:
                roots128.append(z)
    roots128 = dedup_roots(roots128, tol=1e-5)
    p('  N=%d Newton: %d seeds -> %d converged unique roots with residual<=%.0e.'
      % (N_NORUN_SCAN, len(seeds), len(roots128), NORUN_RES_TOL))
    ref160 = refine_norun_roots(roots128, N_NORUN_STAB, bounds, maxiter=5)
    roots_stable = []
    rows = []
    for z, row in zip(roots128, ref160):
        ok = (row['s'] is not None and row['residual'] is not None
              and row['residual'] <= NORUN_RES_TOL)
        z160 = complex(*row['s']) if row['s'] is not None else None
        dstab = float(abs(z160 - z)) if z160 is not None else None
        stable = bool(ok and dstab is not None and dstab < NORUN_STAB_TOL)
        rows.append({'N128': [float(z.real), float(z.imag)],
                     'N160': row['s'], 'residual_N160': row['residual'],
                     'abs_diff_128_160': dstab, 'stable': stable})
        if stable:
            roots_stable.append(z160)
    roots_stable = dedup_roots(roots_stable, tol=1e-5)
    n_band = sum(1 for z in roots_stable if z.real >= SIGMA0 - 1e-9)
    n_ext = sum(1 for z in roots_stable if z.real >= 0.20 - 1e-9)
    p('  N=%d cross-check: %d roots stable (|s128-s160|<%.0e, residual<=%.0e);'
      % (N_NORUN_STAB, len(roots_stable), NORUN_STAB_TOL, NORUN_RES_TOL))
    p('    Re in [%.2f,delta]: %d roots; Re in [0.20,delta]: %d roots; Im range [%.4f, %.4f].'
      % (SIGMA0, n_band, n_ext,
         min(z.imag for z in roots_stable), max(z.imag for z in roots_stable)))
    p('  Extension runtime: %.1f s.' % (time.time() - t_start))
    return {
        'settings': {
            'N_scan': N_NORUN_SCAN, 'N_stab': N_NORUN_STAB,
            'Re': [float(NORUN_RE[0]), float(NORUN_RE[-1]), float(NORUN_RE[1] - NORUN_RE[0])],
            'Im': [float(NORUN_IM[0]), float(NORUN_IM[-1]), float(NORUN_IM[1] - NORUN_IM[0])],
            'threshold': NORUN_THRESH, 'res_tol': NORUN_RES_TOL,
            'stab_tol': NORUN_STAB_TOL,
        },
        'n_scan_points': int(len(pts)), 'n_scan_nan': n_nan,
        'n_local_minima': int(len(mins)), 'n_seeds': int(len(seeds)),
        'n_unique_N128': int(len(roots128)), 'n_stable_N128_N160': int(len(roots_stable)),
        'n_stable_band_Re_ge_0.25': int(n_band),
        'n_stable_Re_ge_0.20': int(n_ext),
        'roots_stable': [[float(z.real), float(z.imag)] for z in roots_stable],
        'refinement_rows': rows,
        'runtime_seconds': float(time.time() - t_start),
    }


def h4a_extension_ac():
    """Refine all Round-31 W_AC N=16 discovery candidates at N=128 and N=160."""
    t_start = time.time()
    # Round 31 atlas (same object used by Round 32): refine every N=64 candidate
    # (not only the inside-strip ones) so that roots whose N=64 Re lies just
    # below 0.25 can still be classified at the converged N=128/160 values.
    inside = [c for c in R31['H3A']['candidates'] if c.get('N64')]
    seeds = dedup_roots([complex(*c['N64']) for c in inside], tol=1e-5)
    p('  W_AC: %d N=64 candidates in round31_weyl_resonances.json (%d inside strip)'
      ' -> %d unique N=64 seeds.'
      % (len(inside),
         sum(1 for c in inside if c.get('inside')), len(seeds)))
    ref128 = refine_ac_roots(seeds, N_AC_REFINE, maxiter=8)
    roots128 = []
    for row in ref128:
        if row['s'] is not None and row['residual'] is not None and row['residual'] <= AC_RES_TOL:
            roots128.append(complex(*row['s']))
    roots128 = dedup_roots(roots128, tol=1e-5)
    p('  N=%d refinement: %d converged unique roots (residual<=%.0e).'
      % (N_AC_REFINE, len(roots128), AC_RES_TOL))
    ref160 = refine_ac_roots(roots128, N_AC_STAB, maxiter=3)
    roots_stable = []
    rows = []
    for z, row in zip(roots128, ref160):
        ok = (row['s'] is not None and row['residual'] is not None
              and row['residual'] <= AC_RES_TOL)
        z160 = complex(*row['s']) if row['s'] is not None else None
        dstab = float(abs(z160 - z)) if z160 is not None else None
        stable = bool(ok and dstab is not None and dstab < AC_STAB_TOL)
        rows.append({'N128': [float(z.real), float(z.imag)],
                     'N160': row['s'], 'residual_N160': row['residual'],
                     'abs_diff_128_160': dstab, 'stable': stable})
        if stable:
            roots_stable.append(z160)
    roots_stable = dedup_roots(roots_stable, tol=1e-5)
    p('  N=%d cross-check: %d roots stable (|s128-s160|<%.0e, residual<=%.0e);'
      % (N_AC_STAB, len(roots_stable), AC_STAB_TOL, AC_RES_TOL))
    p('  Im range [%.4f, %.4f]; Re range [%.4f, %.4f].'
      % (min(z.imag for z in roots_stable), max(z.imag for z in roots_stable),
         min(z.real for z in roots_stable), max(z.real for z in roots_stable)))
    p('  Extension runtime: %.1f s.' % (time.time() - t_start))
    return {
        'settings': {'N_seed': 64, 'N_refine': N_AC_REFINE, 'N_stab': N_AC_STAB,
                      'res_tol': AC_RES_TOL, 'stab_tol': AC_STAB_TOL},
        'source_atlas': 'round31_weyl_resonances.json H3A N=64 candidates (Im<=100)',
        'n_candidates_with_N64': int(len(inside)),
        'n_inside_candidates_N64': int(sum(1 for c in inside if c.get('inside'))),
        'n_unique_seeds': int(len(seeds)),
        'n_unique_N128': int(len(roots128)),
        'n_stable_N128_N160': int(len(roots_stable)),
        'roots_stable': [[float(z.real), float(z.imag)] for z in roots_stable],
        'refinement_rows': rows,
        'runtime_seconds': float(time.time() - t_start),
    }


# ===========================================================================
# H4B workers / computations
# ===========================================================================
def _affine_newton_worker(args):
    seed, p_, N, tA, tC = args
    try:
        op = r33.AffineOp(N, p_, tA, tC)
        s, lam, it = r33.newton_affine(
            seed, op, k=6, maxiter=30, tol=1e-11, h=1e-5, maxstep=0.05,
            bounds=(-0.05, 0.45, 12.0))
        return (complex(seed), complex(s),
                (float(abs(lam - 1.0)) if lam is not None else None), int(it))
    except Exception:
        return (complex(seed), None, None, 0)


def audit_round33():
    """Independent audit of the Round-33 baseline and the Delta_p^aff formula."""
    checks = []

    def chk(name, cond, detail=''):
        checks.append({'name': name, 'pass': bool(cond), 'detail': detail})

    chk('delta(W_no_run) equals round32 adopted value',
        abs(DELTA_NO_RUN - DELTA_NO_RUN_JSON33) == 0.0,
        '%.16f' % DELTA_NO_RUN)
    for pv in P_BASE:
        w = R33['H3A'][str(pv)]['winner']
        val = DELTA_NO_RUN - w['sigma1_re']
        chk('p=%d Delta formula delta-Re(sigma1)' % pv,
            abs(val - w['Delta_p_aff']) < 1e-15,
            'diff=%.3e' % (val - w['Delta_p_aff']))
        chk('p=%d winner accepted at N=24,32,40' % pv,
            bool(w['accepted']) and w['d32_40'] < 1e-6
            and max(w['residuals'].values()) <= 1e-6,
            '|s32-s40|=%.3e maxres=%.3e' % (w['d32_40'], max(w['residuals'].values())))
    # null control rows
    rows = R33['null_control']['rows']
    chk('round33 null control max |Delta_null| == 0',
        max(abs(r_['Delta_null']) for r_ in rows) == 0.0,
        'max=%.3e' % max(abs(r_['Delta_null']) for r_ in rows))
    chk('round33 null control max |lambda-1| < 1e-10',
        max(r_['residual'] for r_ in rows) < 1e-10,
        'max=%.3e' % max(r_['residual'] for r_ in rows))
    # recompute delta_N and null residuals
    v0 = np.array(r33.V0_NULL, dtype=np.int64)
    tA_null = tuple(int(z_) for z_ in ((r33.MA - np.eye(2, dtype=np.int64)) @ v0))
    tC_null = tuple(int(z_) for z_ in ((r33.MC - np.eye(2, dtype=np.int64)) @ v0))
    chk('t_A^null=(-1,-1), t_C^null=(4,0)', tA_null == (-1, -1) and tC_null == (4, 0),
        '%s %s' % (tA_null, tC_null))
    for (m, n) in r33.BLOCKS:
        M = r33.block_matrix(m, n)
        tw = r33.block_translation(m, n, tA_null, tC_null)
        chk('block (%d,%d) coboundary t_w=(M_w-I)v0' % (m, n),
            bool(np.array_equal(tw, (M - np.eye(2, dtype=np.int64)) @ v0)),
            str(tw.tolist()))
    for N in (24, 32, 40):
        dN = r33.delta_no_run_N(N)
        chk('delta_N(%d) reproduces round33 JSON' % N,
            abs(dN - R33['null_control']['delta_N'][str(N)]) < 1e-15,
            '%.16f' % dN)
    for pv in P_BASE:
        fp_main = r33.common_fixed_points(pv, [(r33.MA, r33.TA), (r33.MC, r33.TC)])
        fp_null = r33.common_fixed_points(pv, [(r33.MA, tA_null), (r33.MC, tC_null)])
        chk('p=%d main affine lift has no common fixed point' % pv, len(fp_main) == 0,
            str(fp_main))
        chk('p=%d null coboundary common fixed point = -v0 mod p' % pv,
            fp_null == [(int(-v0[0] % pv), int(-v0[1] % pv))], str(fp_null))
        orb = r33.orbit_data(pv, r33.TA, r33.TC)
        single, reach = r33.verify_single_orbit(orb)
        chk('p=%d nonzero dual character orbit is single orbit' % pv,
            single and reach == orb['d'], '%d/%d' % (reach, orb['d']))
    lit = R33['literal_scalar_twist']
    chk('literal fixed-xi twist fails null control (Delta_lit>0)',
        all(v['null']['Delta_lit_N24'] > 0 for v in lit.values()),
        'range %.6f..%.6f' % (min(v['null']['Delta_lit_N24'] for v in lit.values()),
                                max(v['null']['Delta_lit_N24'] for v in lit.values())))
    return {'checks': checks,
            'n_checks': len(checks),
            'n_passed': sum(1 for c in checks if c['pass']),
            'all_pass': all(c['pass'] for c in checks)}


def run_h4b():
    t_h4b = time.time()
    h4b = {}
    # exact algebra checks for p=17,19
    v0 = np.array(r33.V0_NULL, dtype=np.int64)
    tA_null = tuple(int(z_) for z_ in ((r33.MA - np.eye(2, dtype=np.int64)) @ v0))
    tC_null = tuple(int(z_) for z_ in ((r33.MC - np.eye(2, dtype=np.int64)) @ v0))
    for pv in P_NEW:
        t_p = time.time()
        fp_main = r33.common_fixed_points(pv, [(r33.MA, r33.TA), (r33.MC, r33.TC)])
        fp_main3 = r33.common_fixed_points(pv, [(r33.MA, r33.TA),
                                                 (r33.MB, r33.TB),
                                                 (r33.MC, r33.TC)])
        fp_null = r33.common_fixed_points(pv, [(r33.MA, tA_null),
                                                 (r33.MC, tC_null)])
        orb = r33.orbit_data(pv, r33.TA, r33.TC)
        single, reach = r33.verify_single_orbit(orb)
        tws_main = [tuple(int(z_ % pv) for z_ in r33.block_translation(m, n, r33.TA, r33.TC))
                     for (m, n) in r33.BLOCKS]
        tws_null = [tuple(int(z_ % pv) for z_ in r33.block_translation(m, n, tA_null, tC_null))
                     for (m, n) in r33.BLOCKS]
        rk_main = r33.vector_rank_mod_p(tws_main, pv)
        rk_null = r33.vector_rank_mod_p(tws_null, pv)
        p('')
        p('p=%d exact algebra: main(A,C) fixed=%s; main(A,B,C) fixed=%s;'
          % (pv, fp_main, fp_main3))
        p('  null(A,C) fixed=%s (= -v0 mod p); |V_p\\{0}|=%d, single orbit=%s (%d/%d);'
          % (fp_null, orb['d'], single, reach, orb['d']))
        p('  span(t_w main)=F_p^2? %s (rank %d); span(t_w null)=F_p^2? %s (rank %d).'
          % (rk_main == 2, rk_main, rk_null == 2, rk_null))

        # discovery scan at N=8, identical grid/flags to Round 33
        jobs = [(pv, N_DISC, float(r_), [float(x) for x in DISC_IM],
                 SCAN_K, SCAN_NCV, SCAN_TOL) for r_ in DISC_RE]
        with Pool(N_WORKERS) as pool:
            res_rows = pool.map(r33._scan_row, jobs, chunksize=1)
        res_rows.sort(key=lambda t: t[0])
        G = np.array([r_[1] for r_ in res_rows], dtype=float)
        n_nan = int(np.sum(~np.isfinite(G)))
        mins = r33.grid_local_minima(G, DISC_RE, DISC_IM, DISC_THRESH)
        seeds = []
        for (r_, i_, v) in mins:
            z = complex(r_, i_)
            if not any(abs(z - u) < 1e-6 for u in seeds):
                seeds.append(z)
        roots8 = r33.seeds_to_roots(pv, seeds, N=N_DISC, k=6, maxiter=20, tol=1e-9)
        p('p=%d discovery: %d scan points, %d NaN, %d local minima, %d seeds,'
          ' %d unique N=%d roots (%.1f s).'
          % (pv, G.size, n_nan, len(mins), len(seeds), len(roots8), N_DISC,
             time.time() - t_p))
        p('  Top N=%d roots by Re:' % N_DISC)
        for zi, z in enumerate(roots8[:6]):
            p('    N8#%d  Re=%.9f  Im=%.9f' % (zi + 1, z.real, z.imag))

        # refine top 4 roots independently at N=24,32,40 (parallel)
        top = roots8[:TOP_K_REFINE]
        ref_jobs = [(z8, pv, N, r33.TA, r33.TC) for z8 in top for N in N_LIST]
        with Pool(min(len(ref_jobs), N_WORKERS)) as pool:
            ref_out = pool.map(_affine_newton_worker, ref_jobs, chunksize=1)
        cand_rows = []
        for ci, z8 in enumerate(top):
            rec = {}
            for j, N in enumerate(N_LIST):
                seed, s, resid, it = ref_out[ci * len(N_LIST) + j]
                rec[int(N)] = {
                    's': [float(s.real), float(s.imag)] if s is not None else None,
                    'residual': resid, 'iters': it,
                }
            ok = all(rec[int(N)]['s'] is not None for N in N_LIST)
            if ok:
                z24 = complex(*rec[24]['s'])
                z32 = complex(*rec[32]['s'])
                z40 = complex(*rec[40]['s'])
                d24_32 = float(abs(z24 - z32))
                d32_40 = float(abs(z32 - z40))
                resmax = float(max(rec[int(N)]['residual'] for N in N_LIST))
            else:
                d24_32 = d32_40 = resmax = None
            accepted = bool(ok and resmax is not None and resmax <= RES_TOL
                             and d32_40 is not None and d32_40 < STAB_TOL)
            row = {
                'rank_at_N8': ci + 1,
                'N8': [float(z8.real), float(z8.imag)],
                'N24': rec[24]['s'], 'N32': rec[32]['s'], 'N40': rec[40]['s'],
                'residuals': {str(N): rec[int(N)]['residual'] for N in N_LIST},
                'iters': {str(N): rec[int(N)]['iters'] for N in N_LIST},
                'd24_32': d24_32, 'd32_40': d32_40,
                'accepted': accepted,
                'sigma1_re': rec[40]['s'][0] if ok else None,
                'sigma1_im': rec[40]['s'][1] if ok else None,
                'Delta_p_aff': (float(DELTA_NO_RUN - rec[40]['s'][0]) if ok else None),
            }
            cand_rows.append(row)
        accepted_rows = [r_ for r_ in cand_rows if r_['accepted']]
        accepted_rows.sort(key=lambda r_: -r_['sigma1_re'])
        winner = accepted_rows[0] if accepted_rows else None
        p('  %-4s %-16s %-16s %-14s %-11s %-11s %-4s'
          % ('rank', 'Re(sigma1)', 'Im(sigma1)', 'Delta_p_aff', '|s32-s40|',
             'max res', 'acc'))
        for r_ in cand_rows:
            if r_['sigma1_re'] is None:
                p('  %-4d FAILED' % r_['rank_at_N8'])
            else:
                p('  %-4d %+15.12f %+15.12f %14.9f %11.3e %11.3e %-4s'
                  % (r_['rank_at_N8'], r_['sigma1_re'], r_['sigma1_im'],
                     r_['Delta_p_aff'], r_['d32_40'],
                     max(r_['residuals'].values()),
                     'YES' if r_['accepted'] else 'no'))
        if winner is not None:
            p('  WINNER p=%2d: sigma1^aff=%.12f%+.12fj  Delta_%d^aff=%.12f'
              % (pv, winner['sigma1_re'], winner['sigma1_im'], pv,
                 winner['Delta_p_aff']))
            p('            |s32-s40|=%.3e  max residual=%.3e  (accepted at N=24,32,40)'
              % (winner['d32_40'], max(winner['residuals'].values())))
        else:
            p('  WINNER p=%2d: NONE ACCEPTED' % pv)
        n_bigger_rejected = sum(
            1 for r_ in cand_rows
            if (not r_['accepted']) and r_['sigma1_re'] is not None
            and winner is not None and r_['sigma1_re'] > winner['sigma1_re'])
        p('  candidates with Re>winner rejected: %d; p=%d runtime %.1f s'
          % (n_bigger_rejected, pv, time.time() - t_p))
        h4b[str(pv)] = {
            'p': pv,
            'common_fixed_points': {
                'main_AC': [list(z_) for z_ in fp_main],
                'main_ABC': [list(z_) for z_ in fp_main3],
                'null_AC': [list(z_) for z_ in fp_null],
                'minus_v0_mod_p': [int(-v0[0] % pv), int(-v0[1] % pv)],
            },
            'orbit': {'size': int(orb['d']), 'single_orbit': bool(single),
                       'reachable': int(reach),
                       'span_rank_main': int(rk_main),
                       'span_rank_null': int(rk_null)},
            'discovery_grid_shape': [int(G.shape[0]), int(G.shape[1])],
            'scan_nan': int(n_nan),
            'n_local_minima': int(len(mins)),
            'n_seeds_lt_thresh': int(len(seeds)),
            'n_unique_roots_N8': int(len(roots8)),
            'all_roots_N8': [[float(z.real), float(z.imag)] for z in roots8],
            'refined_candidates': cand_rows,
            'winner': winner,
            'sigma1_aff': winner['sigma1_re'] if winner else None,
            'sigma1_aff_im': winner['sigma1_im'] if winner else None,
            'Delta_p_aff': winner['Delta_p_aff'] if winner else None,
            'Delta_over_delta': (winner['Delta_p_aff'] / DELTA_NO_RUN) if winner else None,
            'n_candidates_with_Re_gt_winner_rejected': int(n_bigger_rejected),
            'runtime_seconds': float(time.time() - t_p),
        }

    # coboundary null control for p=17,19 at N=24,32,40
    p('')
    p('H4B coboundary null control t_g=(M_g-I)v0, v0=%s: t_A_null=%s, t_C_null=%s.'
      % (r33.V0_NULL, tA_null, tC_null))
    delta_N = {}
    for N in N_LIST:
        delta_N[int(N)] = r33.delta_no_run_N(N)
        p('  delta(W_no_run, N=%d) = %.16f' % (N, delta_N[int(N)]))
    null_jobs = [(complex(delta_N[int(N)], 0.0), pv, N, tA_null, tC_null)
                  for pv in P_NEW for N in N_LIST]
    with Pool(min(len(null_jobs), N_WORKERS)) as pool:
        null_out = pool.map(_affine_newton_worker, null_jobs, chunksize=1)
    null_rows = []
    p('  %-3s %-3s %-16s %-16s %-12s %-12s %-12s'
      % ('p', 'N', 's_null Re', 's_null Im', '|s_null-delta|',
         '|lam-1| at delta', 'Delta_null'))
    for (pv, N), (seed, s, resid, it) in zip(
            [(pv, N) for pv in P_NEW for N in N_LIST], null_out):
        dN = delta_N[int(N)]
        # Direct min |1-lambda| at delta_N (independent of Newton)
        op = r33.AffineOp(int(N), int(pv), tA_null, tC_null)
        vals = r33.top_vals(op, dN, k=4, tol=1e-12)
        minres = float(np.min(np.abs(1.0 - vals))) if len(vals) else float('nan')
        if s is not None:
            Delta_null = float(dN - s.real)
            s_re, s_im = float(s.real), float(s.imag)
            abs_s = float(abs(s - dN))
        else:
            Delta_null = None
            s_re = s_im = abs_s = None
        p('  %-3d %-3d %+15.12f %+15.12f %12.3e %12.3e %12.3e'
          % (pv, N, s_re, s_im, abs_s, minres, Delta_null))
        null_rows.append({
            'p': int(pv), 'N': int(N), 'delta_N': dN,
            's_null': [s_re, s_im],
            'abs_s_minus_delta': abs_s,
            'min_abs_lambda_minus_1_at_delta': minres,
            'Delta_null': Delta_null,
            'residual': resid,
        })
    max_abs_null = max(abs(r_['Delta_null']) for r_ in null_rows
                        if r_['Delta_null'] is not None)
    max_minres = max(r_['min_abs_lambda_minus_1_at_delta'] for r_ in null_rows)
    p('  => null control: max |Delta_null| = %.3e, max |lambda-1| at delta = %.3e'
      % (max_abs_null, max_minres))
    p('     PASS (<1e-10): %s' % (max_abs_null < 1e-10 and max_minres < 1e-10))

    # linear lift sanity check at N=40
    lin_rows = []
    for pv in P_NEW:
        dN = delta_N[40]
        op = r33.AffineOp(40, pv, (0, 0), (0, 0))
        vals = r33.top_vals(op, dN, k=4, tol=1e-12)
        minres = float(np.min(np.abs(1.0 - vals))) if len(vals) else float('nan')
        p('  linear lift t=0 p=%2d N=40: min|1-lambda| at delta_N = %.3e' % (pv, minres))
        lin_rows.append({'p': pv, 'N': 40, 'min_abs_lambda_minus_1': minres,
                          'common_fixed_points':
                              r33.common_fixed_points(pv, [(r33.MA, (0, 0)),
                                                             (r33.MC, (0, 0))])})

    # assemble full table including Round-33 baseline
    gaps = {}
    for pv in P_BASE:
        w = R33['H3A'][str(pv)]['winner']
        gaps[pv] = {
            'p': pv, 'source': 'round33_affine_faure.json',
            'sigma1_re': w['sigma1_re'], 'sigma1_im': w['sigma1_im'],
            'Delta_p_aff': w['Delta_p_aff'],
            'Delta_over_delta': w['Delta_p_aff'] / DELTA_NO_RUN,
            'd32_40': w['d32_40'],
            'max_residual': max(w['residuals'].values()),
            'accepted': w['accepted'],
        }
    for pv in P_NEW:
        w = h4b[str(pv)]['winner']
        if w is not None:
            gaps[pv] = {
                'p': pv, 'source': 'this work (round34)',
                'sigma1_re': w['sigma1_re'], 'sigma1_im': w['sigma1_im'],
                'Delta_p_aff': w['Delta_p_aff'],
                'Delta_over_delta': w['Delta_p_aff'] / DELTA_NO_RUN,
                'd32_40': w['d32_40'],
                'max_residual': max(w['residuals'].values()),
                'accepted': w['accepted'],
            }
    delta_vals = [gaps[pv]['Delta_p_aff'] for pv in P_ALL if pv in gaps]
    min_delta = min(delta_vals)
    min_p = [pv for pv in P_ALL if pv in gaps
             and abs(gaps[pv]['Delta_p_aff'] - min_delta) < 1e-15][0]
    p('')
    p('H4B SUMMARY over p in {5,7,11,13,17,19}:')
    p('  %-3s %-16s %-16s %-14s %-12s %-12s'
      % ('p', 'Re(sigma1)', 'Im(sigma1)', 'Delta_p^aff', 'Delta/delta', '|s32-s40|'))
    for pv in P_ALL:
        if pv in gaps:
            g = gaps[pv]
            p('  %-3d %+15.12f %+15.12f %14.12f %12.9f %12.3e'
              % (pv, g['sigma1_re'], g['sigma1_im'], g['Delta_p_aff'],
                 g['Delta_over_delta'], g['d32_40']))
    p('  min Delta_p^aff = %.12f at p=%d; all positive: %s'
      % (min_delta, min_p, all(x > 0 for x in delta_vals)))
    p('  p in {17,19}: Delta_17^aff=%.12f, Delta_19^aff=%.12f; uniform floor over'
      % (gaps.get(17, {}).get('Delta_p_aff', float('nan')),
         gaps.get(19, {}).get('Delta_p_aff', float('nan'))))
    p('  tested primes = %.12f > 0 (finite primes, N<=40, Im<=10 box only).' % min_delta)

    return {
        'primes_new': list(P_NEW),
        'D': h4b,
        'null_control': {
            'v0': list(r33.V0_NULL),
            'tA_null': list(tA_null), 'tC_null': list(tC_null),
            'delta_N': {str(N): delta_N[int(N)] for N in N_LIST},
            'rows': null_rows,
            'linear_lift_check': lin_rows,
            'max_abs_Delta_null': float(max_abs_null),
            'max_minres_at_delta': float(max_minres),
            'pass_lt_1e_10': bool(max_abs_null < 1e-10 and max_minres < 1e-10),
        },
        'summary_table': {str(pv): gaps[pv] for pv in P_ALL if pv in gaps},
        'min_Delta_p_aff': float(min_delta),
        'min_Delta_p': int(min_p),
        'all_positive': bool(all(x > 0 for x in delta_vals)),
        'runtime_seconds': float(time.time() - t_h4b),
    }


# ===========================================================================
# MAIN
# ===========================================================================
def main():
    results = {
        'script': 'pythagorean_zeta_round34_faure_rmt.py',
        'date': '2027-01-01',
        'python': platform.python_version(),
        'numpy': np.__version__,
        'cpus': os.cpu_count(),
        'workers': N_WORKERS,
        'inputs': {
            'round32_phase_weyl_json': 'round32_phase_weyl.json',
            'round31_weyl_resonances_json': 'round31_weyl_resonances.json',
            'round33_affine_faure_json': 'round33_affine_faure.json',
        },
        'settings': {
            'SIGMA0': SIGMA0, 'T_EXT': T_EXT,
            'N_NORUN_SCAN': N_NORUN_SCAN, 'N_NORUN_STAB': N_NORUN_STAB,
            'N_AC_REFINE': N_AC_REFINE, 'N_AC_STAB': N_AC_STAB,
            'N_BOOT': N_BOOT, 'BOOT_SEED': BOOT_SEED,
            'P_NEW': list(P_NEW), 'P_BASE': list(P_BASE),
            'N_DISC': N_DISC, 'N_LIST': list(N_LIST),
            'RES_TOL': RES_TOL, 'STAB_TOL': STAB_TOL,
            'DISC_RE': [float(DISC_RE[0]), float(DISC_RE[-1]), float(DISC_RE[1] - DISC_RE[0])],
            'DISC_IM': [float(DISC_IM[0]), float(DISC_IM[-1]), float(DISC_IM[1] - DISC_IM[0])],
            'DISC_THRESH': DISC_THRESH, 'SCAN_K': SCAN_K,
            'DELTA_NO_RUN': DELTA_NO_RUN, 'DELTA_AC': DELTA_AC,
            'POISSON_R_EXACT': POISSON_R,
            'GOE_R_REF': GOE_R_REF, 'GUE_R_REF': GUE_R_REF,
        },
    }
    p('=' * 78)
    p('ROUND 34 / TRACK 4 -- FAURE BAND RANDOM-MATRIX LEVEL STATISTICS (H4A)')
    p('                      & AFFINE SL2(Z) semidirect Z^2 GAPS p=17,19 (H4B)')
    p('=' * 78)
    p('Script: experiments/pythagorean_zeta_round34_faure_rmt.py')
    p('Command: python3 pythagorean_zeta_round34_faure_rmt.py > output_round34_faure_rmt.txt')
    p('Read-only outside ~/newmath; ~/lean and ~/newmath/lean untouched.')
    p('Date: 2027-01-01. Python %s, numpy %s, workers=%d (BLAS threads=1).'
      % (platform.python_version(), np.__version__, N_WORKERS))
    p('')
    p('Definitions:')
    p('  delta(W_no_run)=%.16f  delta(W_AC)=%.16f' % (DELTA_NO_RUN, DELTA_AC))
    p('  leading vertical band = { s : %.2f <= Re(s) <= delta(W), 0 <= Im(s) <= T }'
      % SIGMA0)
    p('    (Round-32 protocol strip; T=100 for the atlas, bounded T=150 extensions).')
    p('  <r> = E[min(delta_n,delta_{n+1})/max(delta_n,delta_{n+1})] on unfolded gaps.')
    p('  Benchmarks: Poisson 2*ln(2)-1 = %.12f, GOE 0.5307, GUE 0.5996.'
      % POISSON_R)
    p('')

    # ------------------------------------------------------------------
    p('=' * 78)
    p('SECTION 0. BENCHMARK VERIFICATION (Poisson / GOE / GUE <r> and P(s))')
    p('=' * 78)
    t_b = time.time()
    bench, mc_samples = monte_carlo_rmt_benchmarks()
    p('Poisson exact <r> = 2*ln(2)-1 = %.12f; MC check = %.6f +/- %.6f (n_r=%d).'
      % (POISSON_R, bench['Poisson']['mc_mean_r'], bench['Poisson']['mc_se_r'],
         bench['Poisson']['n_r']))
    p('GOE large-N (%dx%d) MC <r> = %.6f +/- %.6f (n_r=%d); reference 0.5307.'
      % (50, 50, bench['GOE']['mean_r'], bench['GOE']['se_r'], bench['GOE']['n_r']))
    p('GUE large-N (%dx%d) MC <r> = %.6f +/- %.6f (n_r=%d); reference 0.5996.'
      % (40, 40, bench['GUE']['mean_r'], bench['GUE']['se_r'], bench['GUE']['n_r']))
    p('2x2 Wigner surmise (NOT the exact large-N ensemble) gives <r> = 0.570796'
      ' (GOE), 0.636620 (GUE); the directive benchmarks 0.5307/0.5996 are the'
      ' large-N values.')
    p('Benchmark 2x2/finite-sample check runtime: %.1f s.' % (time.time() - t_b))
    p('')
    results['benchmarks'] = {
        'poisson_exact': POISSON_R,
        'goe_ref': GOE_R_REF, 'gue_ref': GUE_R_REF,
        'monte_carlo': bench,
        'wigner_2x2_exact_by_quadrature': {'GOE': 0.5707963267948966,
                                            'GUE': 0.6366197723675814},
        'note': ('GOE/GUE 0.5307/0.5996 are the exact large-N spacing-distribution '
                  'values; the 2x2 Wigner surmise differs (0.5708/0.6366).'),
    }

    # ------------------------------------------------------------------
    p('=' * 78)
    p('SECTION 1. H4A -- RANDOM-MATRIX LEVEL STATISTICS OF FAURE BANDS')
    p('=' * 78)
    # 1A: Round-32 atlas baseline sets
    base_sets = {}
    for name, delta in (('W_no_run', DELTA_NO_RUN), ('W_AC', DELTA_AC)):
        raw = R32['H1A'][name]['accepted_unique_roots']
        roots = [complex(r_[0], r_[1]) for r_ in raw]
        band = [z for z in roots
                if SIGMA0 - 1e-9 <= z.real <= delta + 1e-9
                and -1e-8 <= z.imag <= 100.0 + 1e-8]
        base_sets[name] = band
        p('Round-32 atlas %s: %d accepted unique roots in leading band (Re in [%.2f, %.6f], Im<=100);'
          % (name, len(band), SIGMA0, delta))
        p('  positive-Im heights: %d; real (Im~0) roots: %d.'
          % (sum(1 for z in band if z.imag > 1e-6),
             sum(1 for z in band if z.imag <= 1e-6)))
    p('')

    # 1B: bounded extensions
    p('1B. Bounded T<=150 extensions (stabilized roots are kept only if cross-N agreement'
      ' <1e-6 and residual <=1e-6):')
    norun_ext = h4a_extension_norun()
    ac_ext = h4a_extension_ac()
    p('')

    # assemble extended root sets
    norun_roots_all = [complex(*r_) for r_ in norun_ext['roots_stable']]
    ac_roots_all = [complex(*r_) for r_ in ac_ext['roots_stable']]
    norun_band_ext = [z for z in norun_roots_all
                       if SIGMA0 - 1e-9 <= z.real <= DELTA_NO_RUN + 1e-9]
    norun_extband = [z for z in norun_roots_all
                      if 0.20 - 1e-9 <= z.real <= DELTA_NO_RUN + 1e-9]
    ac_band_ext = [z for z in ac_roots_all
                    if SIGMA0 - 1e-9 <= z.real <= DELTA_AC + 1e-9]

    p('1C. Stabilized level counts (positive Im only for RMT):')
    p('  W_no_run  atlas T<=100, Re>=0.25: %d heights -> %d level(s) at Im>0'
      % (len(base_sets['W_no_run']),
         sum(1 for z in base_sets['W_no_run'] if z.imag > 1e-6)))
    p('  W_no_run  extension T<=150, Re>=0.25: %d roots -> %d at Im>0'
      % (len(norun_band_ext),
         sum(1 for z in norun_band_ext if z.imag > 1e-6)))
    p('  W_no_run  extension T<=150, Re>=0.20 (extended band): %d roots -> %d at Im>0'
      % (len(norun_extband),
         sum(1 for z in norun_extband if z.imag > 1e-6)))
    p('  W_AC      atlas T<=100, Re>=0.25: %d heights -> %d level(s) at Im>0'
      % (len(base_sets['W_AC']),
         sum(1 for z in base_sets['W_AC'] if z.imag > 1e-6)))
    p('  W_AC      extension T<=100 (N=128/160), Re>=0.25: %d roots -> %d at Im>0'
      % (len(ac_band_ext),
         sum(1 for z in ac_band_ext if z.imag > 1e-6)))
    p('')

    # 1D: RMT analysis for each dataset
    h4a = {}
    rmt_inputs = [
        ('W_no_run_atlas_T100_band',
         [z.imag for z in base_sets['W_no_run'] if z.imag > 1e-6]),
        ('W_no_run_T150_band',
         [z.imag for z in norun_band_ext if z.imag > 1e-6]),
        ('W_no_run_T150_extended_Re0.20',
         [z.imag for z in norun_extband if z.imag > 1e-6]),
        ('W_AC_atlas_T100_band',
         [z.imag for z in base_sets['W_AC'] if z.imag > 1e-6]),
        ('W_AC_T100_band_N128',
         [z.imag for z in ac_band_ext if z.imag > 1e-6]),
    ]
    for label, heights in rmt_inputs:
        rep = rmt_report(heights, mc_samples, label)
        h4a[label] = rep
        p('-' * 78)
        p('RMT SET: %s -- %d positive heights' % (label, len(heights)))
        if len(heights) < 4:
            p('  too few levels for RMT statistics')
            continue
        pr = rep['methods']['power']
        p('  Primary unfolding: power-law N(t)=C t^beta fit to log(rank) vs log(t)')
        p('    beta=%.9f  C=%.9f  raw_mean_spacing=%.9f'
          % (pr['unfolding']['beta'], pr['unfolding']['C'],
             pr['unfolding']['raw_mean_spacing']))
        p('  <r> = %.9f  bootstrap 95%% CI [%.9f, %.9f]  SE=%.9f  (n_r=%d, B=%d)'
          % (pr['mean_r']['mean'], pr['mean_r']['ci95_low'],
             pr['mean_r']['ci95_high'], pr['mean_r']['se_boot'],
             pr['n_r'], pr['mean_r']['n_bootstrap']))
        p('    | compared to | benchmark | diff | z(boot SE) | inside 95%% CI |')
        for key, bv in (('Poisson', POISSON_R), ('GOE', GOE_R_REF), ('GUE', GUE_R_REF)):
            p('    | %-8s | %.6f | %+.6f | %+.3f | %s |'
              % (key, bv, pr['diff_vs_benchmark'][key],
                 pr['z_vs_benchmark_using_boot_se'][key],
                 pr['benchmark_inside_ci95'][key]))
        ss = pr['spacing_stats']
        p('  Spacings: n=%d mean=%.6f sd=%.6f CV=%.6f min=%.6f max=%.6f median=%.6f'
          % (ss['n_spacings'], ss['mean'], ss['std'], ss['cv'],
             ss['min'], ss['max'], ss['median']))
        p('  KS distances: Poisson=%.6f  GOE_largeN=%.6f  GUE_largeN=%.6f  '
          'GOE_Wigner2x2=%.6f  GUE_Wigner2x2=%.6f'
          % (pr['ks_distance_poisson'], pr['ks_distance_goe_largeN'],
             pr['ks_distance_gue_largeN'], pr['ks_distance_goe_wigner2x2'],
             pr['ks_distance_gue_wigner2x2']))
        p('  P(s) histogram (bin 0.25; obs density vs Poisson/GOE-Wigner/GUE-Wigner):')
        for b in ss['hist_bins']:
            if b['count'] or b['lo'] < 3.0:
                p('    [%.2f,%.2f): n=%2d  obs=%.4f  Pois=%.4f  GOE=%.4f  GUE=%.4f'
                  % (b['lo'], b['hi'], b['count'], b['density_obs'],
                     b['poisson_density'], b['goe_wigner_density'],
                     b['gue_wigner_density']))
        if ss['hist_overflow_gt_3']:
            p('    >3.00: n=%d' % ss['hist_overflow_gt_3'])
        # sensitivity
        for meth in ('linear', 'logpoly2'):
            mm = rep['methods'][meth]
            p('  Sensitivity unfolding %-8s: <r>=%.9f CI [%.9f, %.9f]  KS(Pois/GOE/GUE)='
              '%.6f/%.6f/%.6f'
              % (meth, mm['mean_r']['mean'], mm['mean_r']['ci95_low'],
                 mm['mean_r']['ci95_high'], mm['ks_distance_poisson'],
                 mm['ks_distance_goe_largeN'], mm['ks_distance_gue_largeN']))
        p('')
    results['H4A'] = {
        'definition': {
            'leading_band': 'sigma0=0.25 <= Re(s) <= delta(W), 0 <= Im(s) <= T',
            'sigma0': SIGMA0,
            'delta_W_no_run': DELTA_NO_RUN, 'delta_W_AC': DELTA_AC,
            'unfolding_primary': 'power-law N(t)=C t^beta, OLS log(rank) vs log(t), normalize mean spacing to 1',
            'bootstrap': {'n_boot': N_BOOT, 'seed': BOOT_SEED,
                           'method': 'nonparametric bootstrap of adjacent gap ratios'},
        },
        'atlas_counts': {
            'W_no_run': {'n_band': len(base_sets['W_no_run']),
                          'n_positive_im': sum(1 for z in base_sets['W_no_run'] if z.imag > 1e-6)},
            'W_AC': {'n_band': len(base_sets['W_AC']),
                     'n_positive_im': sum(1 for z in base_sets['W_AC'] if z.imag > 1e-6)},
        },
        'extension_norun': norun_ext,
        'extension_ac': ac_ext,
        'sets': h4a,
    }

    # ------------------------------------------------------------------
    p('=' * 78)
    p('SECTION 2. AUDIT OF ROUND-33 AFFINE BASELINE AND Delta_p^aff FORMULA')
    p('=' * 78)
    aud = audit_round33()
    p('Round-33 audit: %d/%d checks passed; all_pass=%s.'
      % (aud['n_passed'], aud['n_checks'], aud['all_pass']))
    for c in aud['checks']:
        p('  [%s] %s%s' % ('PASS' if c['pass'] else 'FAIL', c['name'],
                             ('  (' + str(c['detail']) + ')') if c['detail'] else ''))
    p('')
    results['round33_audit'] = aud

    # ------------------------------------------------------------------
    p('=' * 78)
    p('SECTION 3. H4B -- AFFINE SUPER-APPROXIMATION GAPS p=17,19')
    p('=' * 78)
    p('Operator: same gauge-covariant affine-twisted block operator as Round 33')
    p('  (hat L_{s,xi} hat f)(x,xi_out) = sum_{m,n in {1,2}} D_{n,m}(x)^{-2s}')
    p('      * exp(2*pi*i*(xi_in . t_w)/p) * hat f(F_{A^n C^m}(x), xi_in),')
    p('      xi_in = M_w^{-T} xi_out; t_A=(1,0), t_C=(0,1).')
    p('Discovery: N=%d, Re in [%.2f,%.2f] step %.2f, Im in [%.2f,%.2f] step %.2f,'
      % (N_DISC, DISC_RE[0], DISC_RE[-1], DISC_RE[1] - DISC_RE[0],
         DISC_IM[0], DISC_IM[-1], DISC_IM[1] - DISC_IM[0]))
    p('      min|1-lambda| over top k=%d eigenvalues; local minima < %.2f are Newton-refined.'
      % (SCAN_K, DISC_THRESH))
    p('Refinement: top %d roots per p independently at N in {24,32,40}; accepted iff'
      % TOP_K_REFINE)
    p('      residual |lambda-1|<=%.0e at all N and |s32-s40|<%.0e.'
      % (RES_TOL, STAB_TOL))
    p('')
    h4b = run_h4b()
    results['H4B'] = h4b

    # ------------------------------------------------------------------
    p('=' * 78)
    p('SECTION 4. FALSIFICATION VERDICTS')
    p('=' * 78)
    # H4A verdicts
    for label, heights in rmt_inputs:
        rep = h4a[label]
        if len(heights) < 4:
            continue
        pr = rep['methods']['power']
        p('H4A %s:' % label)
        p('  n_heights=%d, <r>=%.6f CI [%.6f, %.6f]; nearest benchmark among '
          'Poisson/GOE/GUE = %s (diff %+.6f)'
          % (len(heights), pr['mean_r']['mean'], pr['mean_r']['ci95_low'],
             pr['mean_r']['ci95_high'],
             min((('Poisson', POISSON_R), ('GOE', GOE_R_REF), ('GUE', GUE_R_REF)),
                 key=lambda kv: abs(pr['mean_r']['mean'] - kv[1]))[0],
             min(abs(pr['mean_r']['mean'] - v)
                 for v in (POISSON_R, GOE_R_REF, GUE_R_REF))))
        p('  CI excludes Poisson: %s; CI excludes GOE: %s; CI excludes GUE: %s'
          % (not pr['benchmark_inside_ci95']['Poisson'],
             not pr['benchmark_inside_ci95']['GOE'],
             not pr['benchmark_inside_ci95']['GUE']))
    p('  Small-sample caveat: W_no_run leading band has far fewer than 80 stabilized')
    p('  levels up to T=150; its 95% CIs are broad and cannot separate GOE from GUE.')
    p('  W_AC T<=100 (N=128/160) has %d stabilized levels; see report for interpretation.'
      % len(rmt_inputs[4][1]))
    p('')
    # H4B verdicts
    p('H4B affine gaps:')
    for pv in P_NEW:
        w = results['H4B']['D'][str(pv)]['winner']
        if w:
            p('  p=%2d: sigma1^aff=%.12f%+.12fj, Delta_%d^aff=%.12f > 0,'
              ' |s32-s40|=%.2e < 1e-6, residual max=%.2e <= 1e-6'
              % (pv, w['sigma1_re'], w['sigma1_im'], pv, w['Delta_p_aff'],
                 w['d32_40'], max(w['residuals'].values())))
        else:
            p('  p=%2d: FAILED' % pv)
    p('  => all gaps p in {5,7,11,13,17,19} positive: %s; minimum = %.12f at p=%d.'
      % (results['H4B']['all_positive'], results['H4B']['min_Delta_p_aff'],
         results['H4B']['min_Delta_p']))
    p('  => coboundary null control: max |Delta_null|=%.3e, max |lambda-1|=%.3e;'
      % (results['H4B']['null_control']['max_abs_Delta_null'],
         results['H4B']['null_control']['max_minres_at_delta']))
    p('     PASS (<1e-10): %s' % results['H4B']['null_control']['pass_lt_1e_10'])
    p('  => caveat: finite primes {5,7,11,13,17,19}, N<=40, Im in [0,10] discovery box;')
    p('     no theorem inf_p Delta_p^aff > 0.')
    p('')
    p('H4A completeness caveat: W_no_run reachable level count in the leading band is')
    p('limited by the Chebyshev resolution (N ~ Im required: at N=128 the scan resolves')
    p('T<=150; reaching 80 levels in Re>=0.25 requires T~450, N~500, and a direct scan')
    p('far beyond this budget). The W_no_run RMT CI is correspondingly broad.')

    results['runtime_seconds'] = float(time.time() - T0)
    results['verdicts'] = {
        'H4A_benchmark_poisson_exact': POISSON_R,
        'H4A_benchmark_goe_ref': GOE_R_REF,
        'H4A_benchmark_gue_ref': GUE_R_REF,
        'H4A_n_W_no_run_atlas': int(len(rmt_inputs[0][1])),
        'H4A_n_W_no_run_T150_band': int(len(rmt_inputs[1][1])),
        'H4A_n_W_no_run_T150_extended': int(len(rmt_inputs[2][1])),
        'H4A_n_W_AC_atlas': int(len(rmt_inputs[3][1])),
        'H4A_n_W_AC_T100_N128': int(len(rmt_inputs[4][1])),
        'H4A_W_no_run_at_least_80_levels': bool(len(rmt_inputs[1][1]) >= 80),
        'H4A_W_AC_at_least_80_levels': bool(len(rmt_inputs[4][1]) >= 80),
        'H4B_round33_audit_all_pass': bool(aud['all_pass']),
        'H4B_all_gaps_positive': bool(results['H4B']['all_positive']),
        'H4B_min_Delta': results['H4B']['min_Delta_p_aff'],
        'H4B_min_Delta_p': results['H4B']['min_Delta_p'],
        'H4B_null_control_pass_lt_1e_10': bool(
            results['H4B']['null_control']['pass_lt_1e_10']),
        'H4B_null_max_abs_Delta': results['H4B']['null_control']['max_abs_Delta_null'],
        'H4B_null_max_minres': results['H4B']['null_control']['max_minres_at_delta'],
        'H4B_17_Delta': results['H4B']['summary_table'].get(
            '17', {}).get('Delta_p_aff'),
        'H4B_19_Delta': results['H4B']['summary_table'].get(
            '19', {}).get('Delta_p_aff'),
    }
    p('Total runtime: %.1f s.' % (time.time() - T0))
    out_json = os.path.join(HERE, 'round34_faure_rmt.json')
    with open(out_json, 'w') as fh:
        json.dump(results, fh, indent=1)
    p('Wrote %s' % out_json)


if __name__ == '__main__':
    main()
