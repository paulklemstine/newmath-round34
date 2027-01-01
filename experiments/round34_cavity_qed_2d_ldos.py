#!/usr/bin/env python3
"""Round 34 Track 5 (H5A): 2D spatial-mode Berggren cavity QED vacuum switch
and DC Kubo conductivity.

Deliverables (written under ~/newmath/experiments):
  * output_round34_cavity_qed_2d_ldos.txt   (stdout)
  * round34_cavity_qed_2d_ldos.json          (machine-readable atlas)

Model summary
---------------
Electronic system: 2D square tight-binding lattice LxL (L=20 primary,
L=16 size check), periodic boundary conditions, t=1,
  H_el = -t sum_{<r,r'>} (c_r^dag c_r' + h.c.)
         + sum_r V_r c_r^dag c_r,
  V_(x,y) = 2*lambda*[cos(2*pi*alpha*x + phi_x) + cos(2*pi*alpha*y + phi_y)]
             - mean(V), lambda=0.5, alpha=(sqrt(5)-1)/2,
  phi_x = 2*pi*s/S, phi_y = 2*pi*((3*s) mod S)/S, S=8, s=0..7.

Cavity modes: M=8 modes.  Spatially resolved profiles psi_m(x,y) are
eigenfunctions of a cell-centred finite-volume Laplacian on [0,1]^2 with
Neumann walls and fractional Dirichlet absorption at the top-face apertures:
  K psi = lambda psi,   lambda=k^2,
  (K psi)_p = sum_{neighbours in domain}(psi_p - psi_nb)/h^2
               + 2*f_i*psi_p/h^2   on the top row (j=N-1),
where f_i is the exact fraction of the cell's top face covered by the union
of apertures (aperture weight; Sigma_i f_i*h = |A| exactly).
  - 3-aperture (Generation N=2 Berggren B-gaps): (1/5,1/4) width 1/20,
    (1/3,1/2) width 1/6, (3/5,2/3) width 1/15; total 17/60.
  - matched-width single control: (11/40,67/120), width exactly 17/60.
  - closed-cavity reference: no apertures (pure Neumann), modes of the same
    Laplacian nearest k=50.
Mode amplitudes are bilinearly sampled at the electronic site centres
((i+0.5)/L + 1/(2*N_grid), (j+0.5)/L + 1/(2*N_grid)); the half-FD-cell
offset avoids exact nodal coalescence of the closed p=16 mode at L=16.
Each sampled column is normalized to unit 2-norm, so every mode has the same
total coupling weight ||B[:,m]||_2=1.
The FD eigenvalues are used as the closed-cavity frequencies.  For the open
cavities the FD problem supplies only real mode shapes; complex frequencies
are read from experiments/round32_semiclassical_poles.json (band
k_center=50.0), selecting the M=8 poles with smallest gamma=-2 Im k and then
sorting by Re k ascending; the FD modes are sorted by k ascending and paired
rank-wise.  This is an explicit reduced model, not a BEM mode-shape solver.

Full non-Hermitian single-excitation Hamiltonian (size L^2+M):
  H_tot(g) = [[ H_el,                 g B                  ],
               [ g B^T,  diag(omega_m - omega_c - i gamma_m/2) ]],
  omega_c = 50.0, B real (L^2 x M), gamma_m = -2 Im k_m > 0.
H_tot is complex symmetric; at gamma=0 it is exactly Hermitian.

Observables:
  - 2D IPR of electronic-dominated eigenstates (electronic weight >= 0.5),
    middle 50% by Re(E): p_r = |x_r|^2 / sum_s |x_s|^2, IPR = sum_r p_r^2.
  - D2_scale = -log(IPR_20 / IPR_16) / log(20/16).
  - LDOS at mu=0 (band centre) from the electronic spectral function
      A(E) = -(G(E) - G(E)^dagger)/(2 pi i),
      G(E) = (E + i eta - H_tot)^(-1), E = mu + i eta,
    with eta=0.08 primary (sensitivity eta=0.05,0.12);
      LDOS_total = (1/N) Tr A,  LDOS_contrast = std(rho_r)/mean(rho_r),
      LDOS_IPR = sum_r rho_r^2 / (sum_r rho_r)^2,  rho_r = A_rr.
  - DC Kubo-Greenwood conductivity (units e^2/hbar, spinless; multiply by 2
    for spin):
      sigma_xx(mu) = (2 pi / N) Tr[ V_x A(mu) V_x A(mu) ],
      V_x = i t sum_r (c^dag_{r+x} c_r - c^dag_r c_{r+x})
          = i [H, X]  (t=1, hbar=1),
      sigma_DC = (sigma_xx + sigma_yy)/2.
    The formula is checked in the clean periodic Hermitian limit against the
    analytic k-space sum sigma_xx = (2 pi/N) sum_k v_x(k)^2 L(mu-eps_k)^2,
    v_x(k)=2t sin k_x, L(x)=eta/(pi(x^2+eta^2)).

Configurations:
  3ap           : 3-aperture profiles + 3-aperture complex Round32 poles
  single        : matched 17/60 single-aperture profiles + single poles
  closed        : closed-cavity profiles + closed FD real poles (gamma=0)
  flat_3ap     : flat profiles psi=1/sqrt(N) + same 3-aperture poles (null)
  flat_single  : flat profiles + same single poles (null)
  3ap_lossless : 3-aperture profiles + Re(omega_3ap), gamma=0 (loss control)
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'NUMEXPR_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import scipy.linalg as sla
from scipy.stats import ttest_rel

ROOT = Path('/home/raver1975/newmath')
EXP = ROOT / 'experiments'
POLES_JSON = EXP / 'round32_semiclassical_poles.json'
OUT_JSON = EXP / 'round34_cavity_qed_2d_ldos.json'

DATE = '2027-01-01'
M = 8
BAND_K_CENTER = 50.0
OMEGA_C = BAND_K_CENTER
N_GRID = 80
L_LIST = [20, 16]
L_PRIMARY = 20
G_GRID = [0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5]
LAM = 0.5
ALPHA = (math.sqrt(5.0) - 1.0) / 2.0
S_PHASES = 8
MU = 0.0
ETA_PRIMARY = 0.08
ETA_SENS = [0.05, 0.08, 0.12]
EL_WEIGHT_MIN = 0.5
MID_FRAC = (0.25, 0.75)
N_BOOT = 4000
BOOT_SEED = 3405
P_SIGN_BASE = 0.05

# Exact rational geometry (Generation-N=2 deleted B-gaps)
B_GAPS = ((Fraction(1, 5), Fraction(1, 4)),
           (Fraction(1, 3), Fraction(1, 2)),
           (Fraction(3, 5), Fraction(2, 3)))
SINGLE = ((Fraction(11, 40), Fraction(67, 120)),)
assert sum(b - a for a, b in B_GAPS) == Fraction(17, 60)
assert SINGLE[0][1] - SINGLE[0][0] == Fraction(17, 60)
assert sum(b - a for a, b in B_GAPS) == SINGLE[0][1] - SINGLE[0][0]

# Config table: name -> (profile kind, pole source, lossless flag)
CONFIGS = [
    ('3ap', '3ap', '3ap', False),
    ('single', 'single', 'single', False),
    ('closed', 'closed', 'closed', False),
    ('flat_3ap', 'flat', '3ap', False),
    ('flat_single', 'flat', 'single', False),
    ('3ap_lossless', '3ap', '3ap', True),
]
CONFIG_NAMES = [c[0] for c in CONFIGS]

OBS_KEY = {
    'ipr20': ('20', 'ipr'),
    'ipr16': ('16', 'ipr'),
    'ldos20': ('20', 'ldos'),
    'ldos_contrast20': ('20', 'ldos_contrast'),
    'ldos_ipr20': ('20', 'ldos_ipr'),
    'sigma20': ('20', 'sigma'),
    'sigma_xx20': ('20', 'sigma_xx'),
    'sigma_yy20': ('20', 'sigma_yy'),
    'sigma16': ('16', 'sigma'),
}
OBS_NAMES = ['ipr20', 'ipr16', 'd2_scale', 'ldos20', 'ldos_contrast20',
              'ldos_ipr20', 'sigma20', 'sigma16']


def fmt(x):
    if isinstance(x, (int, np.integer)):
        return str(int(x))
    if isinstance(x, (float, np.floating)):
        return f'{float(x):.9g}'
    return str(x)


def print_table(rows, headers):
    widths = [max(len(str(h)), max((len(str(r[i])) for r in rows), default=0))
              for i, h in enumerate(headers)]
    print('  ' + '  '.join(str(h).ljust(widths[i]) for i, h in enumerate(headers)))
    print('  ' + '  '.join('-' * widths[i] for i in range(len(headers))))
    for r in rows:
        print('  ' + '  '.join(str(c).ljust(widths[i]) for i, c in enumerate(r)))


def to_py(x):
    if isinstance(x, dict):
        return {str(k): to_py(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [to_py(v) for v in x]
    if isinstance(x, np.ndarray):
        return x.tolist()
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, (np.floating,)):
        return float(x)
    if isinstance(x, (np.bool_,)):
        return bool(x)
    return x


# ----------------------------------------------------------------------------
# 1. Round-32 poles (direct from JSON)
# ----------------------------------------------------------------------------
def load_poles():
    d = json.loads(POLES_JSON.read_text())
    geom = d['geometry']
    assert geom['widths_exact'] == ['1/20', '1/6', '1/15'], geom['widths_exact']
    assert geom['total_width_exact'] == '17/60'
    assert str(sum(Fraction(x) for x in geom['widths_exact'])) == '17/60'
    assert geom['matched_single_exact'] == ['11/40', '67/120']
    assert (Fraction('67/120') - Fraction('11/40')) == Fraction(17, 60)

    out = {
        'provenance': {
            'file': str(POLES_JSON.relative_to(ROOT)),
            'script': d.get('script'),
            'date': d.get('date'),
            'geometry': geom,
            'band_k_center': BAND_K_CENTER,
            'selection': ('top M=8 smallest gamma=-2*Im(k) among poles of band '
                           'k_center=50.0, then sorted by Re(k) ascending'),
            'why_band_50': ('band k_center=50.0 has wavelength 2*pi/50=0.1257, i.e. '
                             '2.51 electronic lattice spacings at L=20 and 2.01 at L=16; '
                             'the Round-33 band k_center=300 has wavelength 0.0209, '
                             'below the 1/L resolutions of a 16x16/20x20 sheet'),
        },
        'geoms': {},
    }
    for name in ('3ap', 'single'):
        bands = [b for b in d['bands']
                 if b['geometry'] == name
                 and abs(float(b['k_center']) - BAND_K_CENTER) < 1e-12]
        assert len(bands) == 1, (name, len(bands))
        b = bands[0]
        pool = sorted([(float(kr), -2.0 * float(ki))
                        for kr, ki in b['poles']], key=lambda x: (x[1], x[0]))
        assert len(pool) >= M
        assert all(g > 0.0 for _, g in pool)
        top = pool[:M]
        top = sorted(top, key=lambda x: (x[0], x[1]))  # pair by frequency
        omega = np.array([p[0] for p in top], dtype=float)
        gamma = np.array([p[1] for p in top], dtype=float)
        out['geoms'][name] = {
            'k_center': float(b['k_center']),
            'window_re': b['window_re'],
            'n_found': int(b['n_found']),
            'n_pool': len(pool),
            'omega': omega,
            'gamma': gamma,
            'gamma_mean': float(gamma.mean()),
            'gamma_min': float(gamma.min()),
            'gamma_max': float(gamma.max()),
            'omega_mean': float(omega.mean()),
            'top_poles_sorted_by_omega': [[float(p[0]), float(p[1])]
                                            for p in top],
        }
    return out


# ----------------------------------------------------------------------------
# 2. 2D finite-volume Laplacian and cavity mode profiles
# ----------------------------------------------------------------------------
def aperture_weights(N, apertures):
    """Exact top-face aperture fraction f_i in [0,1] for N columns."""
    h = 1.0 / N
    f = np.zeros(N, dtype=float)
    for i in range(N):
        x0, x1 = i * h, (i + 1) * h
        ov = 0.0
        for lo, hi in apertures:
            a = max(x0, float(lo))
            b = min(x1, float(hi))
            if b > a:
                ov += b - a
        f[i] = min(max(ov / h, 0.0), 1.0)
    return f


def build_laplacian(N, apertures):
    """Cell-centred 5-point stiffness for -Delta on [0,1]^2.
    Neumann on rigid boundaries; Dirichlet u=0 on the aperture part of y=1
    with exact fractional weight f_i (extra diagonal 2 f_i / h^2)."""
    h = 1.0 / N
    n = N * N
    fw = aperture_weights(N, apertures)
    rows, cols, vals = [], [], []

    def idx(i, j):
        return i * N + j

    for i in range(N):
        for j in range(N):
            p = idx(i, j)
            diag = 0.0
            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                ii, jj = i + di, j + dj
                if 0 <= ii < N and 0 <= jj < N:
                    diag += 1.0
                    rows.append(p)
                    cols.append(idx(ii, jj))
                    vals.append(-1.0)
            if j == N - 1:
                diag += 2.0 * fw[i]
            rows.append(p)
            cols.append(p)
            vals.append(diag)
    K = sp.coo_matrix((vals, (rows, cols)), shape=(n, n)).tocsr() / (h * h)
    return K, fw


def solve_modes(N, apertures, sigma_k, M_=M):
    K, fw = build_laplacian(N, apertures)
    vals, vecs = spla.eigsh(K, k=M_, sigma=sigma_k ** 2, which='LM')
    order = np.argsort(vals)
    vals = vals[order]
    vecs = vecs[:, order]
    ks = np.sqrt(np.maximum(vals, 0.0))
    modes = vecs.reshape(N, N, M_)
    # algebraic diagnostics
    res = 0.0
    for m in range(M_):
        v = vecs[:, m]
        r = np.linalg.norm(K @ v - vals[m] * v) / max(abs(vals[m]), 1.0)
        res = max(res, float(r))
    orth = float(np.max(np.abs(vecs.T @ vecs - np.eye(M_))))
    return {
        'ks': ks,
        'modes': modes,
        'values': vals,
        'eigen_residual': res,
        'orthonormality_residual': orth,
        'aperture_overlap': float(fw.sum() / N),
        'fw': fw,
    }


def sample_profiles(modes, N, L):
    """Bilinearly sample FD modes at electronic site centres.

    Site (i,j) is placed at ((i+0.5)/L + 1/(2N), (j+0.5)/L + 1/(2N)).
    The half-FD-cell offset (1/(2N)) avoids exact nodal coalescence of the
    closed-square mode p=16 (or q=16) with the L=16 cell-centre lattice,
    where cos(16*pi*x) vanishes at every (i+0.5)/16; at L=20 the offset is
    a small displacement of 0.125 electronic lattice spacings.
    """
    from scipy.interpolate import RegularGridInterpolator
    xi = (np.arange(N) + 0.5) / N
    xs = (np.arange(L) + 0.5) / L + 0.5 / N
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    pts = np.stack([X.ravel(), Y.ravel()], axis=1)
    out = np.zeros((L * L, modes.shape[2]), dtype=float)
    for m in range(modes.shape[2]):
        itp = RegularGridInterpolator((xi, xi), modes[:, :, m],
                                       bounds_error=False, fill_value=0.0)
        out[:, m] = itp(pts)
    return out


def normalize_profiles(P):
    P = np.array(P, dtype=float, copy=True)
    for m in range(P.shape[1]):
        nrm = float(np.sqrt(np.sum(P[:, m] ** 2)))
        if nrm < 1e-12:
            raise ValueError(f'zero sampled profile for mode {m}')
        P[:, m] /= nrm
    return P


def profile_iprs(P):
    """IPR of each normalized column interpreted as a probability on sites."""
    Q = P ** 2
    Q = Q / Q.sum(axis=0, keepdims=True)
    return np.sum(Q ** 2, axis=0)


# ----------------------------------------------------------------------------
# 3. Electronic 2D lattice and velocity operators
# ----------------------------------------------------------------------------
def build_H_el(L, phase_idx, S=S_PHASES, lam=LAM):
    x = np.arange(L)
    phi_x = 2.0 * np.pi * phase_idx / S
    phi_y = 2.0 * np.pi * ((3 * phase_idx) % S) / S
    VX = 2.0 * lam * np.cos(2.0 * np.pi * ALPHA * x + phi_x)
    VY = 2.0 * lam * np.cos(2.0 * np.pi * ALPHA * x + phi_y)
    V = VX[:, None] + VY[None, :]
    V = V - V.mean()
    N = L * L
    H = np.zeros((N, N), dtype=float)

    def idx(i, j):
        return (i % L) * L + (j % L)

    for i in range(L):
        for j in range(L):
            p = idx(i, j)
            H[p, p] += V[i, j]
            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                H[p, idx(i + di, j + dj)] -= 1.0
    return H


def velocity_matrices(L):
    """V_x = i t (c^dag_{r+x} c_r - c^dag_r c_{r+x}) on the periodic LxL torus."""
    N = L * L

    def idx(i, j):
        return (i % L) * L + (j % L)

    Vx = np.zeros((N, N), dtype=complex)
    Vy = np.zeros((N, N), dtype=complex)
    for i in range(L):
        for j in range(L):
            p = idx(i, j)
            qx = idx(i + 1, j)
            qy = idx(i, j + 1)
            Vx[qx, p] += 1j
            Vx[p, qx] -= 1j
            Vy[qy, p] += 1j
            Vy[p, qy] -= 1j
    return Vx, Vy


def build_H_tot(L, H_el, B, g, omega, gamma):
    N = L * L
    H = np.zeros((N + M, N + M), dtype=complex)
    H[:N, :N] = H_el
    H[:N, N:] = g * B
    H[N:, :N] = g * B.T
    H[N:, N:] = np.diag((omega - OMEGA_C) - 0.5j * gamma)
    return H


# ----------------------------------------------------------------------------
# 4. Observables and statistics
# ----------------------------------------------------------------------------
def electronic_green(ev, R, R_inv, N, mu, eta):
    """Electronic block of G=(mu+i eta - H)^(-1) via R diag(1/(z-E)) R^{-1}."""
    z = mu + 1j * eta
    c = 1.0 / (z - ev)
    G = R[:N, :] @ (c[:, None] * R_inv[:, :N])
    A_sp = (G.conj().T - G) / (2j * np.pi)
    return A_sp


def evaluate_H(Htot, L, Vx, Vy, etas=(ETA_PRIMARY,)):
    """Diagonalize H_tot once; return IPR and spectral observables for each eta."""
    N = L * L
    nt = Htot.shape[0]
    ev, R = np.linalg.eig(Htot)
    R_inv = np.linalg.inv(R)

    # electronic-dominated states
    R_el = R[:N, :]
    w_el = np.sum(np.abs(R_el) ** 2, axis=0)
    mask = w_el >= EL_WEIGHT_MIN
    n_el_states = int(np.sum(mask))
    p = (np.abs(R_el[:, mask]) ** 2) / w_el[mask][None, :]
    ipr_per_state = np.sum(p ** 2, axis=0)
    order = np.argsort(np.real(ev[mask]))
    ipr_sorted = ipr_per_state[order]
    lo = int(MID_FRAC[0] * n_el_states)
    hi = int(MID_FRAC[1] * n_el_states)
    if hi <= lo:
        lo, hi = 0, n_el_states
    iprs = ipr_sorted[lo:hi]

    out = {
        'ipr': float(np.mean(iprs)),
        'ipr_std': float(np.std(iprs)),
        'ipr_median': float(np.median(iprs)),
        'n_el_states': n_el_states,
        'n_kept': int(len(iprs)),
        'max_imag_eigenvalue': float(np.max(np.imag(ev))),
        'by_eta': {},
    }
    btb = R.T @ R
    off = float(np.max(np.abs(btb - np.diag(np.diag(btb)))))
    for eta in etas:
        A_sp = electronic_green(ev, R, R_inv, N, MU, eta)
        rho = np.real(np.diag(A_sp))
        ldos = float(np.mean(rho))
        ldos_contrast = float(np.std(rho) / np.mean(rho))
        ldos_ipr = float(np.sum(rho ** 2) / (np.sum(rho) ** 2))
        # Kubo-Greenwood trace formula, units e^2/hbar (spinless)
        Cx = Vx @ A_sp
        Cy = Vy @ A_sp
        sig_x = float(np.real(np.sum(Cx * Cx.T))) * (2.0 * np.pi / N)
        sig_y = float(np.real(np.sum(Cy * Cy.T))) * (2.0 * np.pi / N)
        sig_imag_x = float(np.imag(np.sum(Cx * Cx.T))) * (2.0 * np.pi / N)
        sig_imag_y = float(np.imag(np.sum(Cy * Cy.T))) * (2.0 * np.pi / N)
        out['by_eta'][str(eta)] = {
            'ldos': ldos,
            'ldos_contrast': ldos_contrast,
            'ldos_ipr': ldos_ipr,
            'sigma_xx': sig_x,
            'sigma_yy': sig_y,
            'sigma': 0.5 * (sig_x + sig_y),
            'sigma_imag_xx': sig_imag_x,
            'sigma_imag_yy': sig_imag_y,
            'bilinear_orth_offdiag': off,
            'A_hermiticity_residual': float(np.max(np.abs(A_sp - A_sp.conj().T))),
            'rho_min': float(np.min(rho)),
        }
    return out


def stat_mean_se(values):
    arr = np.asarray(values, dtype=float)
    n = len(arr)
    mean = float(np.mean(arr))
    std = float(np.std(arr, ddof=1)) if n > 1 else 0.0
    se = std / math.sqrt(n) if n > 0 else 0.0
    return mean, std, se


def paired_stats(a, b, seed=BOOT_SEED):
    """Paired comparison a-b across S samples."""
    a = np.asarray(a, dtype=float)
    b = np.asarray(b, dtype=float)
    n = len(a)
    d = a - b
    mean_a = float(a.mean())
    mean_b = float(b.mean())
    mean_d = float(d.mean())
    std_d = float(d.std(ddof=1)) if n > 1 else 0.0
    se_d = std_d / math.sqrt(n) if n > 0 else 0.0
    rel_pct = 100.0 * mean_d / mean_b if abs(mean_b) > 1e-300 else float('nan')
    se_rel_pct = 100.0 * se_d / abs(mean_b) if abs(mean_b) > 1e-300 else float('nan')

    # exact sign-flip permutation test over 2^n sign patterns
    obs = abs(float(d.sum()))
    cnt = 0
    for mask in range(1 << n):
        signs = np.array([1.0 if (mask >> i) & 1 else -1.0 for i in range(n)])
        if abs(float(np.dot(signs, d))) >= obs - 1e-12:
            cnt += 1
    p_sign = cnt / float(1 << n)

    if n > 1 and std_d > 0:
        t_stat, p_t = ttest_rel(a, b)
        t_stat = float(t_stat)
        p_t = float(p_t)
    else:
        t_stat, p_t = 0.0, 1.0

    rng = np.random.default_rng(seed)
    boot = []
    for _ in range(N_BOOT):
        idx = rng.integers(0, n, n)
        mb = float(b[idx].mean())
        md = float((a[idx] - b[idx]).mean())
        if abs(mb) > 1e-300:
            boot.append(100.0 * md / mb)
    if boot:
        ci_low = float(np.percentile(boot, 2.5))
        ci_high = float(np.percentile(boot, 97.5))
    else:
        ci_low = ci_high = float('nan')
    return {
        'mean_a': mean_a,
        'mean_b': mean_b,
        'mean_diff': mean_d,
        'std_diff': std_d,
        'se_diff': se_d,
        'rel_shift_pct': float(rel_pct),
        'se_rel_shift_pct': float(se_rel_pct),
        'ci95_rel_shift_pct': [ci_low, ci_high],
        't_stat': t_stat,
        'p_ttest': p_t,
        'p_signflip_exact': float(p_sign),
        'n_samples': int(n),
    }


# ----------------------------------------------------------------------------
# 5. Mandatory audit checks
# ----------------------------------------------------------------------------
def lindblad_audit(poles):
    L = 2
    N = L * L
    Ms = 2
    H_el = build_H_el(L, 0)
    H = np.zeros((N + Ms, N + Ms), dtype=complex)
    H[:N, :N] = H_el
    B = normalize_profiles(np.ones((N, Ms)))
    om = np.array([0.11, -0.07])
    ga = np.array([0.3, 0.7])
    H[:N, N:] = 0.4 * B
    H[N:, :N] = 0.4 * B.T
    H[N:, N:] = np.diag(om - 0.5j * ga)
    d = N + Ms + 1
    H_eff = np.zeros((d, d), dtype=complex)
    H_eff[:N + Ms, :N + Ms] = H
    Lops = []
    for m in range(Ms):
        Lm = np.zeros((d, d), dtype=complex)
        Lm[N + Ms, N + m] = math.sqrt(ga[m])
        Lops.append(Lm)

    def lind(rho):
        return (-1j * (H_eff @ rho - rho @ H_eff.conj().T)
                + sum((Lm @ rho @ Lm.conj().T for Lm in Lops),
                      np.zeros_like(rho)))

    max_tr = 0.0
    for a in range(d):
        for b in range(d):
            E = np.zeros((d, d), dtype=complex)
            E[a, b] = 1.0
            max_tr = max(max_tr, float(abs(np.trace(lind(E)))))
    rng = np.random.default_rng(BOOT_SEED)
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    rho = A @ A.conj().T
    rho /= np.trace(rho)
    tr_rand = float(abs(np.trace(lind(rho))))

    H_eff0 = H_eff.copy()
    H_eff0[N:N + Ms, N:N + Ms] = np.diag(om)
    rho_h = (rho + rho.conj().T) / 2.0
    out0 = -1j * (H_eff0 @ rho_h - rho_h @ H_eff0.conj().T)
    herm0 = float(np.max(np.abs(out0 - out0.conj().T)))
    tr0 = float(abs(np.trace(out0)))

    out = {
        'lindblad_max_abs_trace_over_basis': max_tr,
        'lindblad_random_rho_trace_change': tr_rand,
        'lindblad_gamma0_hermiticity_preservation_residual': herm0,
        'lindblad_gamma0_trace_change': tr0,
    }
    for name in ('3ap', 'single'):
        om8 = poles['geoms'][name]['omega']
        ga8 = poles['geoms'][name]['gamma']
        H8 = np.zeros((N + M, N + M), dtype=complex)
        H8[:N, :N] = H_el
        B8 = normalize_profiles(np.ones((N, M)))
        H8[:N, N:] = 0.7 * B8
        H8[N:, :N] = 0.7 * B8.T
        H8[N:, N:] = np.diag(om8 - OMEGA_C - 0.5j * ga8)
        A2 = rng.normal(size=(N + M, N + M)) + 1j * rng.normal(size=(N + M, N + M))
        rho2 = A2 @ A2.conj().T
        rho2 /= np.trace(rho2)
        lhs = -1j * np.trace((H8 - H8.conj().T) @ rho2)
        rhs = sum(ga8[m] * rho2[N + m, N + m] for m in range(M))
        out[f'lindblad_identity_residual_{name}'] = float(abs(lhs + rhs))
    return out


def kubo_clean_check(L=8, mu=0.5, eta=0.2):
    H = build_H_el(L, 0, lam=0.0)
    Vx, Vy = velocity_matrices(L)
    N = L * L
    G = np.linalg.inv((mu + 1j * eta) * np.eye(N) - H)
    A_sp = (G.conj().T - G) / (2j * np.pi)
    sig_real = float(np.real(np.trace(Vx @ A_sp @ Vx @ A_sp))) * (2.0 * np.pi / N)
    sig_real_y = float(np.real(np.trace(Vy @ A_sp @ Vy @ A_sp))) * (2.0 * np.pi / N)
    n = np.arange(L)
    k = 2.0 * np.pi * n / L
    KX, KY = np.meshgrid(k, k, indexing='ij')
    eps = -2.0 * (np.cos(KX) + np.cos(KY))
    vx = 2.0 * np.sin(KX)
    Lf = eta / (np.pi * ((mu - eps) ** 2 + eta ** 2))
    sig_analytic = float((2.0 * np.pi / N) * np.sum(vx ** 2 * Lf ** 2))
    return {
        'sigma_real_space_xx': sig_real,
        'sigma_real_space_yy': sig_real_y,
        'sigma_analytic_kspace_xx': sig_analytic,
        'relative_residual': abs(sig_real - sig_analytic) / abs(sig_analytic),
        'anisotropy_residual': abs(sig_real - sig_real_y),
    }


def closed_dispersion_check(N=12):
    K, _ = build_laplacian(N, [])
    vals = np.linalg.eigvalsh(K.toarray())
    h = 1.0 / N
    exact = []
    for p in range(N):
        for q in range(N):
            lx = (2.0 - 2.0 * math.cos(p * math.pi * h)) / (h * h)
            ly = (2.0 - 2.0 * math.cos(q * math.pi * h)) / (h * h)
            exact.append(lx + ly)
    exact = np.sort(np.array(exact))
    return {
        'N': N,
        'max_relative_eigenvalue_residual': float(
            np.max(np.abs(vals - exact)) / np.max(exact)),
    }


def audit_checks(poles, mode_data, profile_data):
    checks = {}
    L = 20
    N = L * L
    omega = poles['geoms']['3ap']['omega']
    gamma = poles['geoms']['3ap']['gamma']
    B = profile_data[L]['3ap']
    H0 = build_H_el(L, 0)
    checks['H_el_hermiticity_residual'] = float(np.max(np.abs(H0 - H0.conj().T)))
    H_herm = build_H_tot(L, H0, B, 0.5, omega, np.zeros(M))
    checks['H_tot_gamma0_hermiticity_residual'] = float(
        np.max(np.abs(H_herm - H_herm.conj().T)))
    checks['H_tot_gamma0_symmetry_residual'] = float(
        np.max(np.abs(H_herm - H_herm.T)))
    H_nh = build_H_tot(L, H0, B, 0.5, omega, gamma)
    anti = H_nh - H_nh.conj().T
    expected = -1j * np.diag(np.concatenate([np.zeros(N), gamma]))
    checks['H_tot_gamma_pos_antihermitian_residual'] = float(
        np.max(np.abs(anti - expected)))
    checks['H_tot_gamma_pos_symmetry_residual'] = float(
        np.max(np.abs(H_nh - H_nh.T)))

    checks.update(lindblad_audit(poles))
    checks.update({f'kubo_clean_{k}': v
                    for k, v in kubo_clean_check().items()})
    checks.update({f'closed_dispersion_{k}': v
                    for k, v in closed_dispersion_check().items()})

    # Mode solver diagnostics
    for gname in ('closed', '3ap', 'single'):
        md = mode_data[gname]
        checks[f'mode_eigen_residual_{gname}'] = md['eigen_residual']
        checks[f'mode_orthonormality_residual_{gname}'] = md['orthonormality_residual']
        if gname != 'closed':
            checks[f'aperture_overlap_{gname}'] = md['aperture_overlap']
    # Flat null parity
    flat = profile_data[L]['flat']
    checks['flat_column_norm_residual'] = float(
        np.max(np.abs(np.sum(flat ** 2, axis=0) - 1.0)))
    BtB = flat.T @ flat
    sv = np.linalg.svd(flat, compute_uv=False)
    checks['flat_rank'] = int(np.sum(sv > 1e-10))
    checks['flat_offdiag_max'] = float(np.max(np.abs(BtB - np.eye(M))))
    checks['flat_same_poles_max_diff'] = 0.0
    checks['flat_same_poles_note'] = 'flat_3ap uses poles["3ap"] verbatim'

    # Green's function eigenbasis vs direct LU
    ev, R = np.linalg.eig(H_nh)
    R_inv = np.linalg.inv(R)
    A_spec = electronic_green(ev, R, R_inv, N, MU, ETA_PRIMARY)
    btb = R.T @ R
    off = float(np.max(np.abs(btb - np.diag(np.diag(btb)))))
    z = MU + 1j * ETA_PRIMARY
    G_lu = np.linalg.inv(z * np.eye(N + M) - H_nh)[:N, :N]
    A_lu = (G_lu.conj().T - G_lu) / (2j * np.pi)
    checks['green_spectral_vs_lu_max_abs_diff'] = float(
        np.max(np.abs(A_spec - A_lu)))
    checks['bilinear_orthogonality_offdiag'] = off
    checks['A_hermiticity_residual'] = float(
        np.max(np.abs(A_spec - A_spec.conj().T)))
    checks['A_positive_min_eigenvalue'] = float(
        np.min(np.linalg.eigvalsh((A_spec + A_spec.conj().T) / 2.0)))

    # Passivity and spectral sum rule on a non-Hermitian case (L=16)
    L2 = 16
    N2 = L2 * L2
    H2 = build_H_tot(L2, build_H_el(L2, 0), profile_data[L2]['3ap'],
                      1.0, omega, gamma)
    ev2 = np.linalg.eigvals(H2)
    checks['passivity_max_imag_eigenvalue_3ap_g1'] = float(
        np.max(np.imag(ev2)))
    # Exact integral of Tr A(E) over [-Lcut,Lcut] using the analytic arctan
    # of each Lorentzian with width w_n = eta_sr - Im(E_n) > 0.
    eta_sr = 0.05
    Lcut = 1.0e7
    w = eta_sr - np.imag(ev2)
    xr = np.real(ev2)
    assert np.min(w) > 0.0
    integral = float(np.sum((np.arctan((Lcut - xr) / w)
                              - np.arctan((-Lcut - xr) / w)) / np.pi))
    Eg = np.linspace(-15.0, 15.0, 6001)
    trA = np.zeros_like(Eg)
    for evn in ev2:
        trA += -(1.0 / np.pi) * np.imag(1.0 / (Eg + 1j * eta_sr - evn))
    checks['spectral_sum_rule_integral'] = integral
    checks['spectral_sum_rule_n_states'] = int(N2 + M)
    checks['spectral_sum_rule_residual'] = float(abs(integral - (N2 + M)))
    checks['spectral_TrA_min'] = float(np.min(trA))
    checks['spectral_min_lorentz_width'] = float(np.min(w))
    return checks


# ----------------------------------------------------------------------------
# 6. Main
# ----------------------------------------------------------------------------
def main():
    try:
        sys.stdout.reconfigure(line_buffering=True)
    except Exception:
        pass
    t0 = time.time()
    print('=' * 78)
    print('Round 34 Track 5 (H5A): 2D spatial-mode Berggren cavity QED')
    print('  2D tight-binding sheet + spatially resolved 2D cavity modes + DC Kubo')
    print('=' * 78)
    print(f'date               : {DATE}')
    print(f'input poles        : {POLES_JSON.relative_to(ROOT)}')
    print(f'electronic lattice : LxL square, L in {L_LIST} (primary L={L_PRIMARY}), '
          f'periodic BC, t=1, lambda={LAM}, S_phases={S_PHASES}')
    print(f'alpha               : (sqrt5-1)/2 = {ALPHA:.15f}')
    print(f'cavity modes       : M={M}, FD grid N={N_GRID}, band k_center={BAND_K_CENTER}, '
          f'omega_c={OMEGA_C}')
    print(f'coupling grid     : g_LM = {G_GRID}')
    print(f'Fermi energy / eta : mu={MU}, eta={ETA_PRIMARY} '
          f'(sensitivity eta={ETA_SENS})')
    print(f'states kept        : electronic weight >= {EL_WEIGHT_MIN}, '
          f'middle {int(100*(MID_FRAC[1]-MID_FRAC[0]))}% by Re(E)')
    print(f'configs             : {CONFIG_NAMES}')

    # ---- poles ----
    poles = load_poles()
    print('\n' + '=' * 78)
    print('1. EXACT GEOMETRY, ROUND-32 POLES (band k_center=50), FD CAVITY MODES')
    print('=' * 78)
    print('geometry: 3-ap widths 1/20,1/6,1/15 -> total 17/60; '
          'matched single 11/40..67/120 width 17/60')
    for name in ('3ap', 'single'):
        pg = poles['geoms'][name]
        print(f'\n[{name}] n_found={pg["n_found"]} in band k={BAND_K_CENTER}; '
              f'top-8 by smallest gamma, sorted by omega')
        rows = []
        for m in range(M):
            om = pg['omega'][m]
            ga = pg['gamma'][m]
            rows.append([m, f'{om:.12f}', f'{ga:.12f}', f'{om:.12f}',
                         f'{-0.5*ga:.12f}', f'{om/ga:.6f}'])
        print_table(rows, ['m', 'omega_m', 'gamma_m', 'Re k_m', 'Im k_m',
                             'Q_m=omega/gamma'])
        print(f'  mean omega={pg["omega_mean"]:.12f} '
              f'mean gamma={pg["gamma_mean"]:.12f} '
              f'min gamma={pg["gamma_min"]:.12f} max gamma={pg["gamma_max"]:.12f}')
        print(f'  detunings omega_m-{OMEGA_C}: '
              f'min={pg["omega"].min()-OMEGA_C:+.12f} '
              f'max={pg["omega"].max()-OMEGA_C:+.12f}')
    print(f'\n  mean gamma ratio 3ap/single = '
          f'{poles["geoms"]["3ap"]["gamma_mean"]/poles["geoms"]["single"]["gamma_mean"]:.6f} '
          f'({100*(poles["geoms"]["3ap"]["gamma_mean"]/poles["geoms"]["single"]["gamma_mean"]-1):+.3f}%)')

    # ---- FD modes ----
    mode_data = {}
    for gname, aps in (('closed', ()), ('3ap', B_GAPS), ('single', SINGLE)):
        mode_data[gname] = solve_modes(N_GRID, aps, BAND_K_CENTER, M)
        md = mode_data[gname]
        if aps:
            mask = md['fw'] > 0.5
            top = md['modes'][:, N_GRID - 1, :]
            rms_in = float(np.sqrt(np.mean(top[mask, :] ** 2)))
            rms_out = float(np.sqrt(np.mean(top[~mask, :] ** 2)))
        else:
            rms_in = rms_out = float('nan')
        md['top_rms_inside'] = rms_in
        md['top_rms_outside'] = rms_out
        print(f'\nFD Laplacian modes [{gname}] N={N_GRID}: '
              f'k={np.array2string(md["ks"], precision=4)}')
        print(f'  aperture_overlap={md["aperture_overlap"]:.12f} '
              f'eigen_residual={md["eigen_residual"]:.3e} '
              f'orthonormality_residual={md["orthonormality_residual"]:.3e}')
        if aps:
            print(f'  top-row RMS inside apertures={rms_in:.6f} '
                  f'outside={rms_out:.6f} ratio={rms_in/rms_out:.6f}')
    # subspace overlaps on FD grid
    overlaps = {}
    for a, b in (('3ap', 'closed'), ('single', 'closed'), ('3ap', 'single')):
        A = mode_data[a]['modes'].reshape(-1, M)
        B = mode_data[b]['modes'].reshape(-1, M)
        C = A.T @ B
        sv = np.linalg.svd(C, compute_uv=False)
        overlaps[f'{a}_vs_{b}'] = {
            'principal_cosines': sv.tolist(),
            'max_abs_overlap': float(np.max(np.abs(C))),
        }
        print(f'  subspace overlap {a} vs {b}: principal cosines = '
              f'{np.array2string(sv, precision=4)}')

    # ---- sampled profiles ----
    profile_data = {}
    profile_diag = {}
    for L in L_LIST:
        profile_data[L] = {}
        profile_diag[str(L)] = {}
        for gname in ('closed', '3ap', 'single'):
            P = normalize_profiles(sample_profiles(mode_data[gname]['modes'],
                                                    N_GRID, L))
            profile_data[L][gname] = P
            iprs = profile_iprs(P)
            btb = P.T @ P
            off = float(np.max(np.abs(btb - np.eye(M))))
            profile_diag[str(L)][gname] = {
                'profile_ipr': iprs.tolist(),
                'profile_ipr_mean': float(iprs.mean()),
                'profile_ipr_min': float(iprs.min()),
                'profile_ipr_max': float(iprs.max()),
                'gram_offdiag_max': off,
            }
            print(f'  sampled L={L} [{gname}] profile IPR mean={iprs.mean():.5f} '
                  f'(min={iprs.min():.5f}, max={iprs.max():.5f}, '
                  f'uniform=1/{L*L}={1.0/(L*L):.5f}); '
                  f'max|B^T B - I| offdiag={off:.3e}')
        profile_data[L]['flat'] = normalize_profiles(np.ones((L * L, M)))
        iprs_flat = profile_iprs(profile_data[L]['flat'])
        profile_diag[str(L)]['flat'] = {
            'profile_ipr': iprs_flat.tolist(),
            'profile_ipr_mean': float(iprs_flat.mean()),
            'profile_ipr_min': float(iprs_flat.min()),
            'profile_ipr_max': float(iprs_flat.max()),
            'gram_offdiag_max': 0.0,
        }

    # ---- audit ----
    print('\n' + '=' * 78)
    print('2. MANDATORY AUDIT: HERMITICITY, LINDBLAD, KUBO FORMULA, NULL PARITY')
    print('=' * 78)
    checks = audit_checks(poles, mode_data, profile_data)
    for k, v in checks.items():
        if isinstance(v, str):
            print(f'  {k:52s} = {v}')
        elif isinstance(v, int):
            print(f'  {k:52s} = {v}')
        else:
            print(f'  {k:52s} = {v:.6e}')
    pass_herm = checks['H_tot_gamma0_hermiticity_residual'] < 1e-14
    pass_anti = checks['H_tot_gamma_pos_antihermitian_residual'] < 1e-14
    pass_lind = (checks['lindblad_max_abs_trace_over_basis'] < 1e-14 and
                  checks['lindblad_random_rho_trace_change'] < 1e-14)
    pass_kubo = checks['kubo_clean_relative_residual'] < 1e-12
    pass_green = checks['green_spectral_vs_lu_max_abs_diff'] < 1e-12
    pass_flat = (checks['flat_column_norm_residual'] < 1e-12 and
                  checks['flat_rank'] == 1)
    pass_sum = checks['spectral_sum_rule_residual'] < 1e-3
    print(f'  PASS Hermiticity (<1e-14)      : {pass_herm}')
    print(f'  PASS anti-Hermitian part       : {pass_anti}')
    print(f'  PASS Lindblad trace (<1e-14)  : {pass_lind}')
    print(f'  PASS Kubo clean check (<1e-12): {pass_kubo}')
    print(f'  PASS spectral G vs LU (<1e-12): {pass_green}')
    print(f'  PASS flat null parity          : {pass_flat}')
    print(f'  PASS spectral sum rule (<1e-3): {pass_sum}')
    checks['pass_hermiticity'] = bool(pass_herm)
    checks['pass_antihermitian'] = bool(pass_anti)
    checks['pass_lindblad'] = bool(pass_lind)
    checks['pass_kubo_clean'] = bool(pass_kubo)
    checks['pass_green_vs_lu'] = bool(pass_green)
    checks['pass_flat_null_parity'] = bool(pass_flat)
    checks['pass_spectral_sum_rule'] = bool(pass_sum)

    # ---- main grid ----
    print('\n' + '=' * 78)
    print('3. MAIN GRID: 2D IPR, LDOS, DC KUBO CONDUCTIVITY')
    print('=' * 78)
    samples = {c: {str(L): {f'{g:.2f}': [] for g in G_GRID}
                    for L in L_LIST} for c in CONFIG_NAMES}
    etas_by_L = {str(L): (ETA_SENS if L == L_PRIMARY else [ETA_PRIMARY])
                  for L in L_LIST}

    for L in L_LIST:
        Vx, Vy = velocity_matrices(L)
        etas = etas_by_L[str(L)]
        # pre-build coupling matrices for this L
        B_for = {c[0]: (profile_data[L]['flat'] if c[1] == 'flat'
                          else profile_data[L][c[1]]) for c in CONFIGS}
        print(f'\n[computing L={L}: {L*L} sites, phases={S_PHASES}, '
              f'g={len(G_GRID)}, configs={len(CONFIGS)}]')
        for si in range(S_PHASES):
            H_el = build_H_el(L, si)
            for gi, g in enumerate(G_GRID):
                if g == 0.0:
                    # gap-independent: no coupling, compute once per (L, phase)
                    res0 = evaluate_H(build_H_tot(L, H_el,
                                                   profile_data[L]['flat'],
                                                   0.0,
                                                   poles['geoms']['3ap']['omega'],
                                                   poles['geoms']['3ap']['gamma']),
                                       L, Vx, Vy, etas)
                    for cname in CONFIG_NAMES:
                        samples[cname][str(L)][f'{g:.2f}'].append(res0)
                    continue
                for cname, prof_kind, pole_kind, lossless in CONFIGS:
                    if pole_kind == 'closed':
                        omega = mode_data['closed']['ks'].copy()
                        gamma = np.zeros(M)
                    else:
                        omega = poles['geoms'][pole_kind]['omega'].copy()
                        gamma = (np.zeros(M) if lossless
                                 else poles['geoms'][pole_kind]['gamma'].copy())
                    H = build_H_tot(L, H_el, B_for[cname], g, omega, gamma)
                    res = evaluate_H(H, L, Vx, Vy, etas)
                    samples[cname][str(L)][f'{g:.2f}'].append(res)
        print(f'  done L={L} at t={time.time()-t0:.1f}s')

    # ---- aggregate tables ----
    table = {}
    for cname in CONFIG_NAMES:
        table[cname] = {}
        for L in L_LIST:
            table[cname][str(L)] = {}
            for g in G_GRID:
                gs = f'{g:.2f}'
                recs = samples[cname][str(L)][gs]
                row = {
                    'n_samples': len(recs),
                    'max_imag_eigenvalue': max(r['max_imag_eigenvalue']
                                                 for r in recs),
                    'n_el_states': int(recs[0]['n_el_states']),
                    'n_kept': int(recs[0]['n_kept']),
                    'ipr_mean': float(np.mean([r['ipr'] for r in recs])),
                    'ipr_std': float(np.std([r['ipr'] for r in recs], ddof=1)),
                    'ipr_se': float(np.std([r['ipr'] for r in recs], ddof=1)
                                    / math.sqrt(len(recs))),
                }
                for eta in etas_by_L[str(L)]:
                    ekey = str(eta)
                    vals = [r['by_eta'][ekey] for r in recs]
                    for obs in ('ldos', 'ldos_contrast', 'ldos_ipr',
                                'sigma', 'sigma_xx', 'sigma_yy'):
                        arr = np.array([v[obs] for v in vals])
                        row[f'{obs}_eta{ekey}_mean'] = float(arr.mean())
                        row[f'{obs}_eta{ekey}_se'] = float(
                            arr.std(ddof=1) / math.sqrt(len(arr)))
                    row[f'sigma_imag_max_eta{ekey}'] = float(max(
                        max(abs(v['sigma_imag_xx']), abs(v['sigma_imag_yy']))
                        for v in vals))
                    row[f'A_hermiticity_max_eta{ekey}'] = float(max(
                        v['A_hermiticity_residual'] for v in vals))
                    row[f'rho_min_eta{ekey}'] = float(min(
                        v['rho_min'] for v in vals))
                table[cname][str(L)][gs] = row

    # D2_scale per sample then mean/se
    d2_table = {}
    for cname in CONFIG_NAMES:
        d2_table[cname] = {}
        for g in G_GRID:
            gs = f'{g:.2f}'
            r20 = [r['ipr'] for r in samples[cname]['20'][gs]]
            r16 = [r['ipr'] for r in samples[cname]['16'][gs]]
            vals = []
            for a, b in zip(r20, r16):
                if a > 0 and b > 0:
                    vals.append(-math.log(a / b) / math.log(20.0 / 16.0))
            arr = np.array(vals)
            d2_table[cname][gs] = {
                'values': vals,
                'mean': float(arr.mean()),
                'std': float(arr.std(ddof=1)),
                'se': float(arr.std(ddof=1) / math.sqrt(len(arr))),
            }

    # helper to get observable sample vector
    def obs_vec(cname, obs):
        if obs == 'd2_scale':
            return {f'{g:.2f}': d2_table[cname][f'{g:.2f}']['values']
                    for g in G_GRID}
        Lkey, field = OBS_KEY[obs]
        out = {}
        for g in G_GRID:
            gs = f'{g:.2f}'
            if field in ('ldos', 'ldos_contrast', 'ldos_ipr', 'sigma',
                          'sigma_xx', 'sigma_yy'):
                out[gs] = [r['by_eta'][str(ETA_PRIMARY)][field]
                            for r in samples[cname][Lkey][gs]]
            else:
                out[gs] = [r[field] for r in samples[cname][Lkey][gs]]
        return out

    for cname in CONFIG_NAMES:
        print(f'\n[{cname}] L=20 table (eta={ETA_PRIMARY})')
        rows = []
        for g in G_GRID:
            gs = f'{g:.2f}'
            t20 = table[cname]['20'][gs]
            d2 = d2_table[cname][gs]
            rows.append([
                gs,
                f'{t20["ipr_mean"]:.6f}',
                f'{d2["mean"]:.6f}',
                f'{t20[f"ldos_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t20[f"ldos_contrast_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t20[f"ldos_ipr_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t20[f"sigma_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t20[f"sigma_eta{ETA_PRIMARY}_se"]:.6f}',
                f'{t20[f"sigma_xx_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t20[f"sigma_yy_eta{ETA_PRIMARY}_mean"]:.6f}',
            ])
        print_table(rows, ['g', 'IPR20', 'D2_scale', 'LDOS', 'LDOScontr',
                            'LDOSIPR', 'sigmaDC', 'sigSE', 'sig_xx',
                            'sig_yy'])
    for cname in CONFIG_NAMES:
        print(f'\n[{cname}] L=16 table (eta={ETA_PRIMARY})')
        rows = []
        for g in G_GRID:
            gs = f'{g:.2f}'
            t16 = table[cname]['16'][gs]
            rows.append([
                gs,
                f'{t16["ipr_mean"]:.6f}',
                f'{t16[f"ldos_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t16[f"ldos_contrast_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t16[f"sigma_eta{ETA_PRIMARY}_mean"]:.6f}',
                f'{t16[f"sigma_eta{ETA_PRIMARY}_se"]:.6f}',
            ])
        print_table(rows, ['g', 'IPR16', 'LDOS16', 'LDOScontr16',
                            'sigmaDC16', 'sigSE16'])
    print('\n[D2_scale = -log(IPR20/IPR16)/log(20/16)] summary means:')
    rows = []
    for g in G_GRID:
        gs = f'{g:.2f}'
        rows.append([gs] + [f'{d2_table[c][gs]["mean"]:.6f}'
                             for c in CONFIG_NAMES])
    print_table(rows, ['g'] + CONFIG_NAMES)

    # ---- shifts ----
    print('\n' + '=' * 78)
    print('4. SHIFTS AND STATISTICAL SIGNIFICANCE (paired over S=8 phases)')
    print('=' * 78)
    comparisons = [
        ('vs_single', '3ap', 'single'),
        ('vs_closed', '3ap', 'closed'),
        ('vs_flat_3ap', '3ap', 'flat_3ap'),
        ('vs_flat_single', '3ap', 'flat_single'),
        ('vs_lossless', '3ap', '3ap_lossless'),
        ('flat_3ap_vs_flat_single', 'flat_3ap', 'flat_single'),
        ('single_vs_flat_single', 'single', 'flat_single'),
    ]
    shifts = {}
    for cname, A, B in comparisons:
        shifts[cname] = {}
        for obs in OBS_NAMES:
            va = obs_vec(A, obs)
            vb = obs_vec(B, obs)
            shifts[cname][obs] = {}
            for g in G_GRID:
                gs = f'{g:.2f}'
                seed = BOOT_SEED + 17 * len(shifts[cname][obs])
                shifts[cname][obs][gs] = paired_stats(va[gs], vb[gs],
                                                       seed=seed)
        # compact table
        print(f'\n[{A} minus {B}]  percent shift (mean over S={S_PHASES} phases)')
        rows = []
        for g in G_GRID:
            gs = f'{g:.2f}'
            rows.append([gs] + [
                f'{shifts[cname][o][gs]["rel_shift_pct"]:+.3f}%'
                for o in OBS_NAMES])
        print_table(rows, ['g'] + OBS_NAMES)
        for o in OBS_NAMES:
            arr = np.array([shifts[cname][o][f'{g:.2f}']['rel_shift_pct']
                             for g in G_GRID])
            imax = int(np.argmax(np.abs(arr)))
            st = shifts[cname][o][f'{G_GRID[imax]:.2f}']
            print(f'  max |shift| {o:16s} = {abs(arr[imax]):8.3f}% '
                  f'({arr[imax]:+.3f}% at g={G_GRID[imax]:.2f}; '
                  f'se={st["se_rel_shift_pct"]:.3f}%, '
                  f'CI95=[{st["ci95_rel_shift_pct"][0]:+.3f},'
                  f'{st["ci95_rel_shift_pct"][1]:+.3f}]%, '
                  f'p_sign={st["p_signflip_exact"]:.4f})')

    # ---- switching contrast sigma_DC ----
    print('\n' + '=' * 78)
    print('5. SWITCHING CONTRAST: 3-APERTURE OPEN VS CLOSED (sigma_DC L=20)')
    print('=' * 78)
    rows = []
    for g in G_GRID:
        gs = f'{g:.2f}'
        st = shifts['vs_closed']['sigma20'][gs]
        rows.append([
            gs,
            f'{st["mean_a"]:.6f}',
            f'{st["mean_b"]:.6f}',
            f'{st["mean_diff"]:+.6f}',
            f'{st["se_diff"]:.6f}',
            f'{st["rel_shift_pct"]:+.3f}%',
            f'[{st["ci95_rel_shift_pct"][0]:+.3f},'
            f'{st["ci95_rel_shift_pct"][1]:+.3f}]%',
            f'{st["p_signflip_exact"]:.4f}',
        ])
    print_table(rows, ['g', 'sigma_3ap', 'sigma_closed', 'diff', 'SE(diff)',
                        'rel%', '95% CI rel%', 'p_signflip'])
    rows = []
    for g in G_GRID:
        gs = f'{g:.2f}'
        st = shifts['vs_single']['sigma20'][gs]
        rows.append([
            gs,
            f'{st["mean_a"]:.6f}',
            f'{st["mean_b"]:.6f}',
            f'{st["rel_shift_pct"]:+.3f}%',
            f'[{st["ci95_rel_shift_pct"][0]:+.3f},'
            f'{st["ci95_rel_shift_pct"][1]:+.3f}]%',
            f'{st["p_signflip_exact"]:.4f}',
        ])
    print('\n[sigma_DC 3ap vs single control]')
    print_table(rows, ['g', 'sigma_3ap', 'sigma_single', 'rel%',
                        '95% CI rel%', 'p_signflip'])
    rows = []
    for g in G_GRID:
        gs = f'{g:.2f}'
        st = shifts['vs_flat_3ap']['sigma20'][gs]
        rows.append([
            gs,
            f'{st["mean_a"]:.6f}',
            f'{st["mean_b"]:.6f}',
            f'{st["rel_shift_pct"]:+.3f}%',
            f'[{st["ci95_rel_shift_pct"][0]:+.3f},'
            f'{st["ci95_rel_shift_pct"][1]:+.3f}]%',
            f'{st["p_signflip_exact"]:.4f}',
        ])
    print('\n[sigma_DC 3ap vs flat uniform-coupling null (same poles)]')
    print_table(rows, ['g', 'sigma_3ap', 'sigma_flat', 'rel%',
                        '95% CI rel%', 'p_signflip'])

    # ---- falsification decision ----
    print('\n' + '=' * 78)
    print('6. FALSIFICATION CRITERIA AND VERDICT')
    print('=' * 78)
    core_obs = ['ipr20', 'd2_scale', 'sigma20', 'ldos20', 'ldos_contrast20']
    crit = {}
    for o in core_obs:
        max_s = max(abs(shifts['vs_single'][o][f'{g:.2f}']['rel_shift_pct'])
                    for g in G_GRID)
        max_f = max(abs(shifts['vs_flat_3ap'][o][f'{g:.2f}']['rel_shift_pct'])
                    for g in G_GRID)
        max_c = max(abs(shifts['vs_closed'][o][f'{g:.2f}']['rel_shift_pct'])
                     for g in G_GRID)
        max_fs = max(abs(shifts['vs_flat_single'][o][f'{g:.2f}']['rel_shift_pct'])
                      for g in G_GRID)
        crit[o] = {
            'max_abs_pct_vs_single': float(max_s),
            'max_abs_pct_vs_flat_3ap': float(max_f),
            'max_abs_pct_vs_closed': float(max_c),
            'max_abs_pct_vs_flat_single': float(max_fs),
            'lt5_vs_single': bool(max_s < 5.0),
            'lt5_vs_flat_3ap': bool(max_f < 5.0),
            'lt5_vs_both_single_and_flat': bool(max_s < 5.0 and max_f < 5.0),
        }
        print(f'  {o:18s}: max|%| vs single={max_s:7.3f}% '
              f'vs flat_3ap={max_f:7.3f}% vs closed={max_c:7.3f}% '
              f'vs flat_single={max_fs:7.3f}%  '
              f'<5% vs both={crit[o]["lt5_vs_both_single_and_flat"]}')

    # Statistical significance of switching contrast (3ap vs closed) for sigma20
    def significant(obs, comp, alpha=0.05):
        out = {}
        for g in G_GRID:
            gs = f'{g:.2f}'
            st = shifts[comp][obs][gs]
            out[gs] = {
                'p_signflip': st['p_signflip_exact'],
                'ci95_rel': st['ci95_rel_shift_pct'],
                'significant_raw': bool(st['p_signflip_exact'] < alpha),
                'significant_bonferroni_7g': bool(
                    st['p_signflip_exact'] < alpha / len(G_GRID)),
            }
        return out
    sig_tests = {}
    for comp in ('vs_closed', 'vs_single', 'vs_flat_3ap', 'vs_flat_single'):
        for o in core_obs:
            sig_tests[f'{comp}:{o}'] = significant(o, comp)

    # Literal any-observable positive points: >=5% shift vs BOTH single and
    # uniform-coupling null AND p<0.05 vs both at the same g.
    positive_obs = []
    for o in ('ipr20', 'd2_scale', 'sigma20'):
        for g in G_GRID:
            gs = f'{g:.2f}'
            s1 = shifts['vs_single'][o][gs]
            sf = shifts['vs_flat_3ap'][o][gs]
            if (abs(s1['rel_shift_pct']) >= 5.0 and
                    abs(sf['rel_shift_pct']) >= 5.0 and
                    s1['p_signflip_exact'] < 0.05 and
                    sf['p_signflip_exact'] < 0.05):
                positive_obs.append({'obs': o, 'g': g})
    # Stronger, physics-specific positive criterion: conductance or 2D IPR
    # (not the ill-conditioned two-size D2 ratio) >=5% vs both controls.
    specific_points = []
    for o in ('ipr20', 'sigma20'):
        for g in G_GRID:
            gs = f'{g:.2f}'
            s1 = shifts['vs_single'][o][gs]
            sf = shifts['vs_flat_3ap'][o][gs]
            if (abs(s1['rel_shift_pct']) >= 5.0 and
                    abs(sf['rel_shift_pct']) >= 5.0 and
                    s1['p_signflip_exact'] < 0.05 and
                    sf['p_signflip_exact'] < 0.05):
                specific_points.append({'obs': o, 'g': g})
    # Open-vs-closed switching contrast in sigma_DC
    sw_sig = [g for g in G_GRID
               if shifts['vs_closed']['sigma20'][f'{g:.2f}']['p_signflip_exact'] < 0.05]
    sw_gt5 = [g for g in G_GRID
               if abs(shifts['vs_closed']['sigma20'][f'{g:.2f}']['rel_shift_pct']) >= 5.0]
    sw_points = [g for g in G_GRID
                  if shifts['vs_closed']['sigma20'][f'{g:.2f}']['p_signflip_exact'] < 0.05
                  and abs(shifts['vs_closed']['sigma20'][f'{g:.2f}']['rel_shift_pct']) >= 5.0]
    H5A_literal_positive = len(positive_obs) > 0
    H5A_specific_positive = len(specific_points) > 0
    if sw_points and not H5A_specific_positive:
        verdict = ('MIXED: open-vs-closed conductance contrast positive at '
                    f'g={sw_points} (raw p<0.05, not Bonferroni); '
                    '3-aperture-specific effect vs matched single and flat-pole '
                    'null NOT ESTABLISHED')
    elif H5A_specific_positive:
        verdict = 'POSITIVE for 3-aperture-specific effect'
    else:
        verdict = 'FALSIFIED (NEGATIVE)'
    print(f'\n  literal any-observable positive points (|shift|>=5% and '
          f'p<0.05 vs both single and flat_3ap): {positive_obs}')
    print(f'  conductance/IPR-specific positive points (excludes D2): '
          f'{specific_points}')
    print(f'  H5A literal any-observable positive: {H5A_literal_positive}')
    print(f'  H5A 3-aperture-specific (sigma/IPR) positive: '
          f'{H5A_specific_positive}')
    print(f'  H5A verdict: {verdict}')
    print(f'  3ap-vs-closed sigma_DC p<0.05 at g={sw_sig}')
    print(f'  3ap-vs-closed sigma_DC |shift|>=5% at g={sw_gt5}')
    print(f'  3ap-vs-closed sigma_DC both at g={sw_points}')
    # Spatial focusing vs pole spectrum separation
    pole_max_sigma = max(
        abs(shifts['flat_3ap_vs_flat_single']['sigma20'][f'{g:.2f}']['rel_shift_pct'])
        for g in G_GRID)
    pole_max_ipr = max(
        abs(shifts['flat_3ap_vs_flat_single']['ipr20'][f'{g:.2f}']['rel_shift_pct'])
        for g in G_GRID)
    print(f'  spatial-focusing effect (3ap vs flat_3ap): '
          f'max|sigma|={crit["sigma20"]["max_abs_pct_vs_flat_3ap"]:.3f}%, '
          f'max|IPR|={crit["ipr20"]["max_abs_pct_vs_flat_3ap"]:.3f}%')
    print(f'  pole-spectrum effect (flat_3ap vs flat_single): '
          f'max|sigma|={pole_max_sigma:.3f}%, max|IPR|={pole_max_ipr:.3f}%')
    print(f'  matched-single effect (single vs flat_single): '
          f'max|sigma|={max(abs(shifts["single_vs_flat_single"]["sigma20"][f"{g:.2f}"]["rel_shift_pct"]) for g in G_GRID):.3f}%, '
          f'max|IPR|={max(abs(shifts["single_vs_flat_single"]["ipr20"][f"{g:.2f}"]["rel_shift_pct"]) for g in G_GRID):.3f}%')
    print(f'  loss effect (3ap vs 3ap_lossless): '
          f'max|sigma|={max(abs(shifts["vs_lossless"]["sigma20"][f"{g:.2f}"]["rel_shift_pct"]) for g in G_GRID):.3f}%, '
          f'max|IPR|={max(abs(shifts["vs_lossless"]["ipr20"][f"{g:.2f}"]["rel_shift_pct"]) for g in G_GRID):.3f}%')

    # ---- eta sensitivity ----
    print('\n' + '=' * 78)
    print('7. SENSITIVITY TO BROADENING eta (L=20)')
    print('=' * 78)
    eta_sens = {}
    for cname in ('3ap', 'single', 'closed', 'flat_3ap'):
        eta_sens[cname] = {}
        for eta in ETA_SENS:
            es = str(eta)
            eta_sens[cname][es] = {}
            for g in G_GRID:
                gs = f'{g:.2f}'
                recs = samples[cname]['20'][gs]
                vals = [r['by_eta'][es]['sigma'] for r in recs]
                eta_sens[cname][es][gs] = {
                    'mean': float(np.mean(vals)),
                    'se': float(np.std(vals, ddof=1) / math.sqrt(len(vals))),
                }
    for eta in ETA_SENS:
        es = str(eta)
        print(f'\n[sigma_DC vs eta={eta}]')
        rows = []
        for g in G_GRID:
            gs = f'{g:.2f}'
            a = eta_sens['3ap'][es][gs]['mean']
            b = eta_sens['single'][es][gs]['mean']
            c = eta_sens['closed'][es][gs]['mean']
            f_ = eta_sens['flat_3ap'][es][gs]['mean']
            rows.append([
                gs, f'{a:.6f}', f'{b:.6f}', f'{c:.6f}', f'{f_:.6f}',
                f'{100*(a-b)/b:+.3f}%', f'{100*(a-c)/c:+.3f}%',
                f'{100*(a-f_)/f_:+.3f}%',
            ])
        print_table(rows, ['g', '3ap', 'single', 'closed', 'flat_3ap',
                            'vs single', 'vs closed', 'vs flat'])

    # ---- write JSON ----
    atlas = {
        'script': 'round34_cavity_qed_2d_ldos.py',
        'date': DATE,
        'directive': 'Round 34 Track 5 H5A: 2D spatial-mode Berggren cavity QED vacuum switch & DC Kubo conductivity',
        'model': {
            'electronic': {
                'lattice': '2D square LxL periodic, t=1, L_list=[20,16]',
                'H_el': '-t sum_{<r,r\'>} (c_r^dag c_r\' + h.c.) + sum_r V_r c_r^dag c_r',
                'V_r': '2*lambda*(cos(2*pi*alpha*x+phi_x)+cos(2*pi*alpha*y+phi_y))-mean, lambda=0.5',
                'alpha': ALPHA,
                'lambda': LAM,
                'S_phases': S_PHASES,
                'phase_rule': 'phi_x=2*pi*s/S, phi_y=2*pi*((3*s)%S)/S, s=0..S-1',
                'mu': MU,
                'eta_primary': ETA_PRIMARY,
                'eta_sensitivity': ETA_SENS,
                'electronic_weight_min': EL_WEIGHT_MIN,
                'middle_fraction': list(MID_FRAC),
            },
            'cavity': {
                'M': M,
                'FD_grid_N': N_GRID,
                'band_k_center': BAND_K_CENTER,
                'omega_c': OMEGA_C,
                'geometry': {
                    'B_gaps_exact': [[str(a), str(b)] for a, b in B_GAPS],
                    'widths_exact': ['1/20', '1/6', '1/15'],
                    'total_width_exact': '17/60',
                    'matched_single_exact': ['11/40', '67/120'],
                },
                'FD_BC': 'Neumann walls; Dirichlet u=0 at apertures with exact fractional top-face weight 2*f_i/h^2; bilinear sampling at site centres ((i+0.5)/L+1/(2N), (j+0.5)/L+1/(2N))',
                'H_tot': '[[H_el, g B],[g B^T, diag(omega_m - omega_c - i gamma_m/2)]]',
                'B_normalization': 'each column unit L2 norm on the LxL sheet; flat columns = 1/sqrt(L^2)',
                'profiles': profile_diag,
                'FD_mode_data': {
                    gname: {
                        'fd_ks': mode_data[gname]['ks'],
                        'eigen_residual': mode_data[gname]['eigen_residual'],
                        'orthonormality_residual': mode_data[gname]['orthonormality_residual'],
                        'aperture_overlap': mode_data[gname]['aperture_overlap'],
                        'top_rms_inside': mode_data[gname]['top_rms_inside'],
                        'top_rms_outside': mode_data[gname]['top_rms_outside'],
                    } for gname in ('closed', '3ap', 'single')
                },
                'subspace_overlaps': overlaps,
            },
            'observables': {
                'IPR': 'sum_r p_r^2, p_r=|x_r|^2/sum|x|^2, electronic weight>=0.5, middle 50% by Re(E)',
                'D2_scale': '-log(IPR_20/IPR_16)/log(20/16)',
                'LDOS': 'rho_r = A_rr(mu=0), A(E)=(G^dag-G)/(2 pi i), G=(E+i eta-H)^(-1)',
                'LDOS_contrast': 'std(rho_r)/mean(rho_r)',
                'LDOS_IPR': 'sum_r rho_r^2/(sum_r rho_r)^2',
                'Kubo': 'sigma_xx=(2*pi/N) Tr[V_x A V_x A] in e^2/hbar spinless; sigma_DC=(sigma_xx+sigma_yy)/2',
                'V_x': 'i*t*(c^dag_{r+x} c_r - c^dag_r c_{r+x}), t=1',
            },
        },
        'poles': {
            name: {k: (v.tolist() if isinstance(v, np.ndarray) else v)
                   for k, v in poles['geoms'][name].items()}
            for name in ('3ap', 'single')
        },
        'provenance': poles['provenance'],
        'audit_checks': checks,
        'main': {
            'configs': CONFIG_NAMES,
            'L_list': L_LIST,
            'g_grid': G_GRID,
            'table': table,
            'd2_scale': {c: {gs: d2_table[c][gs] for gs in d2_table[c]}
                          for c in CONFIG_NAMES},
            'per_phase_samples': {
                c: {Lkey: {gs: [
                    {k: v for k, v in rec.items() if k != 'by_eta'}
                    for rec in samples[c][Lkey][gs]
                ] for gs in samples[c][Lkey]}
                    for Lkey in samples[c]}
                for c in CONFIG_NAMES
            },
            'per_phase_sigma_by_eta': {
                c: {gs: [
                    {ek: rec['by_eta'][ek]['sigma']
                     for ek in rec['by_eta']}
                    for rec in samples[c]['20'][gs]
                ] for gs in [f'{g:.2f}' for g in G_GRID]}
                for c in CONFIG_NAMES
            },
        },
        'shifts': {
            comp: {o: shifts[comp][o] for o in OBS_NAMES}
            for comp in [c[0] for c in comparisons]
        },
        'significance_tests': sig_tests,
        'criteria': {
            'falsification_rule': ('report negative if <5% shift in IPR/D2/conductance '
                                     'relative to both matched single aperture and the '
                                     'spatially uniform-coupling null (same 3ap complex poles)'),
            'core_observables': core_obs,
            'per_observable': crit,
            'literal_positive_points': positive_obs,
            'specific_positive_points': specific_points,
            'H5A_literal_any_observable_positive': bool(H5A_literal_positive),
            'H5A_specific_3ap_positive': bool(H5A_specific_positive),
            'H5A_verdict': verdict,
            'switching_sigma_DC_significant_g': sw_sig,
            'switching_sigma_DC_above_5pct_g': sw_gt5,
            'switching_sigma_DC_significant_and_above_5pct_g': sw_points,
            'spatial_focusing_max_sigma_pct': float(
                crit['sigma20']['max_abs_pct_vs_flat_3ap']),
            'spatial_focusing_max_ipr_pct': float(
                crit['ipr20']['max_abs_pct_vs_flat_3ap']),
            'pole_spectrum_max_sigma_pct': float(pole_max_sigma),
            'pole_spectrum_max_ipr_pct': float(pole_max_ipr),
            'loss_effect_max_sigma_pct': float(
                max(abs(shifts['vs_lossless']['sigma20'][f'{g:.2f}']['rel_shift_pct'])
                    for g in G_GRID)),
        },
        'sensitivity_eta': eta_sens,
        'runtime_seconds': time.time() - t0,
    }
    OUT_JSON.write_text(json.dumps(to_py(atlas), indent=2))
    print('\n' + '=' * 78)
    print('8. VERDICT SUMMARY')
    print('=' * 78)
    print(f'  H5A verdict: {verdict}')
    print(f'  literal positive points: {positive_obs}')
    print(f'  conductance/IPR-specific positive points: {specific_points}')
    print(f'  open-vs-closed sigma_DC significant & >=5% at g: {sw_points}')
    print(f'  runtime seconds: {time.time()-t0:.2f}')
    print(f'  JSON atlas written: {OUT_JSON.relative_to(ROOT)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
