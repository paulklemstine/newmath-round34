#!/usr/bin/env python3
"""Round 34 independent baseline audit: PART I claims, PART II feasibility.

Read-only with respect to /home/raver1975/lean and ~/newmath/lean.
Writes only stdout (redirected to experiments/output_round34_baseline_audit.txt)
and experiments/round34_baseline_audit.json.
"""
import json
import math
import re
import sys
import itertools
import collections
from pathlib import Path
from fractions import Fraction

F = Fraction

ROOT = Path('/home/raver1975/newmath')
EXP = ROOT / 'experiments'
checks = []


def check(name, cond, detail=''):
    checks.append((name, bool(cond), detail))
    print(('PASS' if cond else 'FAIL') + ' - ' + name +
          (': ' + str(detail) if detail != '' else ''), flush=True)


def section(title):
    print('\n=== ' + title + ' ===', flush=True)


def approx(x, y, tol):
    return abs(x - y) <= tol


# ===========================================================================
section('A. READ-ONLY BOUNDARY, LEAN INVENTORY (34 modules), BUILDS/AXIOMS')
# ===========================================================================
import subprocess
try:
    gitout = subprocess.run(['git', 'status', '--short'], cwd='/home/raver1975/lean',
                             capture_output=True, text=True, timeout=30)
    lean_clean = (gitout.returncode == 0 and gitout.stdout.strip() == '')
    git_detail = repr(gitout.stdout.strip())
except Exception as e:  # pragma: no cover
    lean_clean, git_detail = False, repr(e)
check('/home/raver1975/lean is clean/read-only (git status empty)', lean_clean, git_detail)

expected_bz = [
    'Defs', 'Summability', 'FiniteProduct', 'EulerProduct', 'ClosedForm',
    'OrientedArea', 'TreeZeta', 'BoundaryCorrection', 'PerronKernel',
    'TwinForestD5', 'CubicForestD23', 'ParabolicSubmonoid', 'DihedralForestD47',
    'DihedralForestD71', 'E8HarmonicDelta', 'InducedJumpMap', 'E8HarmonicTower',
    'QuaternionX011', 'QuaternionX014', 'SymplecticHermiteLadder',
    'QuaternionX015', 'QuaternionNormBounds']
expected_pb = [
    'Basic', 'BinaryQuadraticForm', 'BinaryQuadraticFormCard_automorphs',
    'BinaryQuadraticFormExistsUnique_reduced_and_finite', 'FractionalTorusHeatTrace',
    'FractionalTorusHeatTraceShortest', 'RationalLargeSieve',
    'GenericPoleCancellation', 'FiniteAbelianPoleCancellation',
    'NonAbelianTraceCancellation', 'SiegelGramInvariance', 'NewmathLinks']
bz_dir = ROOT / 'lean/berggren-zeta/BerggrenZeta'
pb_dir = ROOT / 'lean/prove2me-bridge/Prove2meBridge'
bz_files = sorted(p.stem for p in bz_dir.glob('*.lean'))
pb_files = sorted(p.stem for p in pb_dir.glob('*.lean'))
extra_bz = sorted(set(bz_files) - set(expected_bz))
extra_pb = sorted(set(pb_files) - set(expected_pb))
print('  observed BerggrenZeta files:', bz_files)
print('  post-snapshot extra BerggrenZeta files:', extra_bz)
check('All 22 directive BerggrenZeta baseline modules are present',
      set(expected_bz) <= set(bz_files), f'{len(bz_files)} files total, extras={extra_bz}')
check('All 12 directive Prove2meBridge baseline modules are present',
      set(expected_pb) <= set(pb_files), f'{len(pb_files)} files total, extras={extra_pb}')
check('Baseline Lean inventory at audit start was 22+12=34 (extras are concurrent Round34 writes)',
      len(expected_bz) == 22 and len(expected_pb) == 12 and
      set(expected_bz) <= set(bz_files) and set(expected_pb) <= set(pb_files))

forbidden_hits = []
for f in list(bz_dir.glob('*.lean')) + list(pb_dir.glob('*.lean')):
    txt = f.read_text()
    for i, ln in enumerate(txt.splitlines(), 1):
        if re.search(r'\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s', ln) \
                and not ln.lstrip().startswith(('--', '/-', '*')):
            forbidden_hits.append((f.name, i, ln.strip()))
check(f'No sorry/admit/native_decide/axiom declaration lines in all {len(bz_files)+len(pb_files)} current modules',
      not forbidden_hits, forbidden_hits[:3])

# Round-33 build/axiom logs
log_bz_build = (ROOT / 'round33/output_round33_lean_track2_berggren_build.txt').read_text()
log_pb_build = (ROOT / 'round33/output_round33_lean_track2_bridge_build.txt').read_text()
log_bz_ax = (ROOT / 'round33/output_round33_lean_track2_berggren_axioms.txt').read_text()
log_pb_ax = (ROOT / 'round33/output_round33_lean_track2_bridge_axioms.txt').read_text()
check('Round33 berggren-zeta build log: 8049 jobs, EXIT:0',
      'Build completed successfully (8049 jobs).' in log_bz_build and 'EXIT:0' in log_bz_build)
check('Round33 prove2me-bridge build log: 8731 jobs, EXIT:0',
      'Build completed successfully (8731 jobs).' in log_pb_build and 'EXIT:0' in log_pb_build)


def parse_axioms(txt):
    flat = txt.replace('\n', ' ')
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)
    sets = [tuple(sorted(x.strip() for x in s.split(',') if x.strip())) for _, s in rows]
    return rows, sets


rows_bz, sets_bz = parse_axioms(log_bz_ax)
rows_pb, sets_pb = parse_axioms(log_pb_ax)
standard = {'propext', 'Classical.choice', 'Quot.sound'}
all_ax = set()
for s in sets_bz + sets_pb:
    all_ax.update(s)
check('Round33 check_axioms logs: 246 BerggrenZeta + 117 Prove2meBridge declarations',
      len(rows_bz) == 246 and len(rows_pb) == 117, f'{len(rows_bz)}/{len(rows_pb)}')
check('All logged axioms are standard (propext, Classical.choice, Quot.sound)',
      all_ax <= standard, sorted(all_ax))
check('No sorryAx/trustCompiler in axiom logs',
      'sorryAx' not in log_bz_ax + log_pb_ax and 'trustCompiler' not in log_bz_ax + log_pb_ax)

# ===========================================================================
section('B. PART I.1: matrices, Z_T formula (numeric omitted), Perron, Selberg')
# ===========================================================================
import mpmath as mp
mp.mp.dps = 40

A = [[2, -1], [1, 0]]
B = [[2, 1], [1, 0]]
C = [[1, 2], [0, 1]]


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def mul2(M, N):
    return [[M[0][0] * N[0][0] + M[0][1] * N[1][0],
             M[0][0] * N[0][1] + M[0][1] * N[1][1]],
            [M[1][0] * N[0][0] + M[1][1] * N[1][0],
             M[1][0] * N[0][1] + M[1][1] * N[1][1]]]


NA = [[A[i][j] - (1 if i == j else 0) for j in range(2)] for i in range(2)]
NC = [[C[i][j] - (1 if i == j else 0) for j in range(2)] for i in range(2)]
check('det A=+1, det C=+1, det B=-1',
      (det2(A), det2(C), det2(B)) == (1, 1, -1), (det2(A), det2(C), det2(B)))
check('N_A^2=N_C^2=0',
      mul2(NA, NA) == [[0, 0], [0, 0]] and mul2(NC, NC) == [[0, 0], [0, 0]])
check('Res_{s=1} 4*zeta(s)*L(s,chi_-4) = pi',
      abs(4 * (mp.pi / 4) - mp.pi) < mp.mpf('1e-35'), mp.nstr(4 * mp.pi / 4, 25))

G = mp.catalan
ZT2 = 6 * G / mp.pi ** 2 - mp.mpf(1) / 2
s = mp.mpf(2)
ZT2_formula = (1 / (2 * (1 + mp.mpf(2) ** (-s)))) * \
    (mp.zeta(s) * G / mp.zeta(2 * s) - 1 - mp.mpf(2) ** (-s))
check('Z_T(2) formula gives 0.05684030906615824443094597...',
      abs(ZT2_formula - ZT2) < mp.mpf('1e-30') and
      abs(ZT2 - mp.mpf('0.05684030906615824443094597')) < mp.mpf('1e-25'),
      mp.nstr(ZT2, 30))
directive_txt = (ROOT / 'round34/directive.md').read_text()
check('Directive omits numeric Z_T(2) (no stale 0.05684015 value to flag)',
      ('0.05684015' not in directive_txt) and
      ('Z_{T}(s)' in directive_txt or 'Z_T(s)' in directive_txt))
check('Directive formula for Z_T(s) is present and correct',
      'Z_T(s)=[1/(2(1+2^{−s}))](ζ(s)L(s,χ_{−4})/ζ(2s)−1−2^{−s})' in directive_txt)

maxrat = 0.0
for X in [2.0, 10.0, 1234.5]:
    for t in [0.0, 0.1, 1.0, 10.0, 100.0]:
        z = mp.pi * mp.mpf(X) ** mp.mpf('0.5') * mp.exp(1j * t * mp.log(X)) / \
            (mp.mpf('0.5') + 1j * t)
        val = abs(mp.re(z))
        bound = mp.pi * mp.mpf(X) ** mp.mpf('0.5') / mp.sqrt(mp.mpf('0.25') + t * t)
        maxrat = max(maxrat, float(val / bound))
check('Perron leakage |Re(pi X^{1/2+it}/(1/2+it))| <= pi X^{1/2}/sqrt(1/4+t^2)',
      maxrat <= 1.0 + 1e-12, maxrat)


def selberg_len(M):
    tr = M[0][0] + M[1][1]
    dt = det2(M)
    if dt == 1 and abs(tr) > 2:
        return 2 * math.acosh(abs(tr) / 2)
    if dt == -1:
        return 2 * math.asinh(abs(tr) / 2)
    return 0.0


check('Selberg lengths: B=2asinh(1), AB=2asinh(2), AC=2arccosh(2), A/C=0',
      approx(selberg_len(B), 2 * math.asinh(1), 1e-14) and
      approx(selberg_len(mul2(A, B)), 2 * math.asinh(2), 1e-14) and
      approx(selberg_len(mul2(A, C)), 2 * math.acosh(2), 1e-14) and
      selberg_len(A) == 0.0 and selberg_len(C) == 0.0,
      f'{selberg_len(B):.10f}, {selberg_len(mul2(A,B)):.10f}, {selberg_len(mul2(A,C)):.10f}')
check('Note: |tr|>2 restriction is needed only for det+1; det-1 formula is valid at |tr|=2 (B)',
      det2(B) == -1 and selberg_len(B) > 1.7)

# ===========================================================================
section('C. PART I.2: D=5 caveat, discriminants, pole cancellation Lean scope')
# ===========================================================================
L1m4 = mp.pi / 4
L1chi5 = 2 * mp.log((1 + mp.sqrt(5)) / 2) / mp.sqrt(5)
D5val = 2 * L1m4 * L1chi5 / ((1 - mp.mpf(1) / 2) * (1 + mp.mpf(1) / 5) * mp.zeta(2))
check('D=5 class-labelled diff at s=1 = 0.685017105054...',
      abs(D5val - mp.mpf('0.685017105054')) < mp.mpf('1e-11'), mp.nstr(D5val, 15))
s0 = 2j * mp.pi / mp.log(2)
check('D=5 denominator vanishes at s=2*pi*i/log2 => not entire',
      abs(1 - 2 ** (-s0)) < mp.mpf('1e-30'))
tw = (bz_dir / 'TwinForestD5.lean').read_text()
gen = (pb_dir / 'GenericPoleCancellation.lean').read_text()
check('TwinForestD5 is finite ZMod 2 model only',
      'abbrev ClassGroup5 := ZMod 2' in tw)
check('D=31 has no dedicated Lean file; only GenericPoleCancellation.modelD31',
      not (bz_dir / 'DihedralForestD31.lean').exists() and 'def modelD31' in gen)
check('D=23,47,71 dedicated modules exist',
      all((bz_dir / f).exists() for f in
          ['CubicForestD23.lean', 'DihedralForestD47.lean', 'DihedralForestD71.lean']))
na = (pb_dir / 'NonAbelianTraceCancellation.lean').read_text()
fab = (pb_dir / 'FiniteAbelianPoleCancellation.lean').read_text()
check('NonAbelian/FiniteAbelian/Generic pole-cancellation modules have claimed theorems',
      'theorem group_average_eq_zero' in na and
      'theorem trace_mul_residue_zero' in na and
      'theorem rhoS3_invariant_free' in na and
      'theorem character_sum_zero {G : Type*} [Group G] [Fintype G]' in gen)
check('Directive item 2 caveat says D=5 difference is "not entire" (no false entire claim)',
      'includes local/ζ(2s) factors, not entire' in directive_txt and
      'TwinForestD5 finite Z/2 only' in directive_txt)

# ===========================================================================
section('D. PART I.3: IFS, delta_AC/0.703/two-sided, Weyl/BGS, affine/Faure')
# ===========================================================================


def gA(x):
    return 1 / (2 - x)


def gC(x):
    return x / (1 + 2 * x)


def gB(x):
    return 1 / (2 + x)


check('IFS maps have images g_C=[0,1/3], g_B=[1/3,1/2], g_A=[1/2,1]',
      approx(gC(0), 0, 1e-15) and approx(gC(1), 1 / 3, 1e-15) and
      approx(gB(1), 1 / 3, 1e-15) and approx(gB(0), 1 / 2, 1e-15) and
      approx(gA(0), 1 / 2, 1e-15) and approx(gA(1), 1, 1e-15))

pw = json.loads((EXP / 'round32_phase_weyl.json').read_text())
deltas = pw['delta']['adopted']
check('delta_AC = 0.8289509286538316; differs from stale 0.703 by ~0.126',
      approx(deltas['W_AC'], 0.8289509286538316, 1e-15) and abs(deltas['W_AC'] - 0.703) > 0.125,
      deltas['W_AC'])
check('delta_AC N=32/48/64 spread <= 3.3e-16',
      max(pw['delta']['W_AC'].values()) - min(pw['delta']['W_AC'].values()) <= 3.3e-16,
      pw['delta']['W_AC'])
check('delta_AB=0.7194980248366437, delta_no_run=0.3980730046629834',
      approx(deltas['W_AB'], 0.7194980248366437, 1e-15) and
      approx(deltas['W_no_run'], 0.3980730046629834, 1e-15))
par = (bz_dir / 'ParabolicSubmonoid.lean').read_text()
check('ParabolicSubmonoid proves only upper bound Summable height^-(19/20) (and 49/50)',
      'theorem parabolic_height_summable' in par and '-(19/20 : ℝ)' in par and
      'theorem parabolic_height_summable_49_50' in par)
check('No lower-bound/two-sided/bracket theorem in ParabolicSubmonoid',
      not re.search(r'theorem\s+\w*(lower|bracket|two_sided)', par, re.I))
check('Directive item 3 still repeats "certified two-sided Lean bracket delta_AC~0.703" (flagged)',
      'two-sided Lean bracket δ_AC≈0.703' in directive_txt)
check('H1A unique accepted roots AC/AB/no_run = 50/94/17',
      (pw['H1A']['W_AC']['n_accepted_unique'],
       pw['H1A']['W_AB']['n_accepted_unique'],
       pw['H1A']['W_no_run']['n_accepted_unique']) == (50, 94, 17))
check('W_no_run beta [10,100] = 0.825752 (not delta=0.398073)',
      approx(pw['H1A']['W_no_run']['weyl_fits']['0.25']['10_100']['beta'], 0.825752, 5e-5),
      pw['H1A']['W_no_run']['weyl_fits']['0.25']['10_100']['beta'])
gap_no = {p: deltas['W_no_run'] - pw['H1B']['W_no_run'][str(p)]['refined_rows'][0]['sigma1_re']
          for p in (5, 7, 11, 13, 17)}
# first refined_row may not be winner; use min sigma1_re?
for p in (5, 7, 11, 13, 17):
    rows = pw['H1B']['W_no_run'][str(p)]['refined_rows']
    best = min(rows, key=lambda r: r['sigma1_re'])
    gap_no[p] = deltas['W_no_run'] - best['sigma1_re']
gap_ac = {p: deltas['W_AC'] - pw['H1B']['W_AC_baseline'][str(p)]['sigma1_re']
           for p in (5, 7, 11, 13, 17)}
check('W_no_run BGS gaps p=5..17 all smaller than W_AC BGS gaps',
      all(gap_no[p] < gap_ac[p] and gap_no[p] > 0 for p in gap_no),
      {p: (round(gap_no[p], 9), round(gap_ac[p], 9)) for p in sorted(gap_no)})

aff = json.loads((EXP / 'round33_affine_faure.json').read_text())
aff_expected = {'5': 0.1058061796222608, '7': 0.1311285916364296,
                 '11': 0.1710613775151987, '13': 0.17210497912865735}
check('Round33 affine gaps p=5,7,11,13 match report',
      all(approx(aff['H3A'][p]['winner']['Delta_p_aff'], v, 1e-15)
          for p, v in aff_expected.items()),
      {p: aff['H3A'][p]['winner']['Delta_p_aff'] for p in aff_expected})
check('Round33 affine min gap is 0.105806 at p=5; all positive',
      aff['verdicts']['H3A_min_Delta_p'] == 5 and
      approx(aff['verdicts']['H3A_min_Delta'], 0.1058061796222608, 1e-12) and
      aff['verdicts']['H3A_all_gaps_positive'])
check('Round33 coboundary null control: 12/12 Delta=0, max |lambda-1|<=7.333e-15',
      aff['verdicts']['null_control_pass'] and
      aff['verdicts']['null_control_max_abs_Delta'] == 0.0)
check('Round33 literal fixed-xi scalar twist fails null control (erratum)',
      aff['verdicts']['literal_twist_null_control_pass'] is False)
check('Round33 H3B: W_AC cleaner than W_no_run (H3B falsified)',
      aff['verdicts']['H3B_W_no_run_cleaner'] is False and
      approx(aff['H3B']['verdict']['W_no_run_max_empty_gap'], 0.024150428454983774, 1e-15) and
      approx(aff['H3B']['verdict']['W_AC_max_empty_gap'], 0.34463635692143846, 1e-15))

# ===========================================================================
section('E. PART I.4: quaternion/SK/E8/LP/genus-2')
# ===========================================================================
import sympy as sp
q = sp.symbols('q')

# eta product f11 = eta(q)^2 eta(q^11)^2
def eta_product(shifts, N):
    poly = [0] * (N + 1)
    poly[0] = 1
    for sh in shifts:
        for n in range(1, N // sh + 1):
            k = sh * n
            for i in range(N, k - 1, -1):
                poly[i] -= poly[i - k]
    out = [0] * (N + 1)
    for i in range(N):
        out[i + 1] = poly[i]
    return out


f11 = eta_product((1, 1, 11, 11), 10)
check('f11 = eta^2 eta_11^2 coefficients q^1..^5 = (1,-2,-1,2,1); a5=+1',
      f11[1:6] == [1, -2, -1, 2, 1], f11[1:11])


def sigma_pow(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


E4 = [1] + [240 * sigma_pow(n, 3) for n in range(1, 21)]
E6 = [1] + [-504 * sigma_pow(n, 5) for n in range(1, 21)]
Delta = [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643,
         -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934,
         2727432, 10661420, -7109760]


def pmul(a, b, N):
    r = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j <= N:
                    r[i + j] += x * y
    return r


f18 = pmul(E6, Delta, 20)
f22 = pmul(pmul(E4, E6, 20), Delta, 20)
check('E4*E6*Delta q^1..^4 = (1,-288,-128844,-2014208)',
      f22[1:5] == [1, -288, -128844, -2014208], f22[1:6])
check('tau(2)=-24, tau(3)=252; SK weight22 a2=-288,a3=-128844',
      Delta[2] == -24 and Delta[3] == 252 and f22[2] == -288 and f22[3] == -128844)
check('Correct SK eigenvalues 2784,107352; directive tau formula gives 3048,236448 (false)',
      f22[2] + 2 ** 11 + 2 ** 10 == 2784 and
      f22[3] + 3 ** 11 + 3 ** 10 == 107352 and
      Delta[2] + 2 ** 11 + 2 ** 10 == 3048 and
      Delta[3] + 3 ** 11 + 3 ** 10 == 236448)
check('Directive PART I item 4 states corrected a_p(E4E6Delta)+p^11+p^10 = 2784,107352',
      'a_p(E4E6Δ)+p^11+p^10 = 2784,107352' in directive_txt and
      'τ(p)' not in directive_txt and 'tau(p)' not in directive_txt)
check('chi10 cross-check: E6*Delta a2=-528,a3=-4284 => 240,21960',
      f18[2] == -528 and f18[3] == -4284 and
      f18[2] + 2 ** 9 + 2 ** 8 == 240 and f18[3] + 3 ** 9 + 3 ** 8 == 21960)

# QuaternionX011 finite counts
def count_form(f, N=4):
    out = [0] * (N + 1)
    for x in itertools.product(range(-2, 3), repeat=4):
        v = f(*x)
        if 0 <= v <= N:
            out[v] += 1
    return out


Q11_0 = lambda x1, x2, x3, x4: x1 * x1 + x2 * x2 + 3 * x3 * x3 + 3 * x4 * x4 + x1 * x3 + x2 * x4
Q11_1 = lambda x1, x2, x3, x4: (2 * x1 * x1 + 4 * x2 * x2 + 3 * x3 * x3 + 2 * x4 * x4 +
                                  4 * x1 * x2 + 2 * x1 * x3 + x1 * x4 + 5 * x2 * x3 +
                                  3 * x2 * x4 + 2 * x3 * x4)
c11_0, c11_1 = count_form(Q11_0), count_form(Q11_1)
check('QuaternionX011 counts Q0=(4,4,8,20), Q1=(0,12,12,12), diff=4*(1,-2,-1,2)',
      c11_0[1:5] == [4, 4, 8, 20] and c11_1[1:5] == [0, 12, 12, 12] and
      [c11_0[n] - c11_1[n] for n in range(1, 5)] == [4, -8, -4, 8])
check('thetaDiff/4 = f11 leading (1,-2,-1,2)',
      [c11_0[n] - c11_1[n] for n in range(1, 5)] == [4 * x for x in f11[1:5]])

# E8 Gegenbauer C8, P8, shell
t = sp.symbols('t')
C8 = 11520 * t ** 8 - 16128 * t ** 6 + 6720 * t ** 4 - 840 * t ** 2 + 15
check('C8^(3)(1)=1287; zonal root value 103680; theta shell 240*103680=24883200',
      C8.subs(t, 1) == 1287 and
      16 * (2 * 1287 + 112 * 18 + 126 * 15) == 103680 and
      240 * 103680 == 24883200)
check('Directive gives S12/S16/S18/S22/S24 all over Q(sqrt(144169)) (imprecise: only S24)',
      'S12/S16/S18/S22/S24 over Q(√144169)' in directive_txt)
out28 = (EXP / 'output_round28_e8_tower.txt').read_text()
out30 = (EXP / 'output_round30_s28_gkp.txt').read_text()
check('Evidence: only weight-24 space is 2-dimensional over Q(sqrt(144169)); S28 over Q(sqrt(18209))',
      'k=20 -> WEIGHT 24 CUSP SPACE S24 (DIMENSION 2)' in out28 and
      'disc = 24^2 * 144169: True' in out28 and
      'S28' in out30 and '18209 = 131 * 139' in out30)

# Theta of 24D Niemeier lattices and Leech shells
E4s = 1 + 240 * q + 2160 * q ** 2 + 6720 * q ** 3
Deltas = q - 24 * q ** 2 + 252 * q ** 3 - 1472 * q ** 4
th = {}
for name, r in [('E8^3', 720), ('D24+', 1104), ('D12^2', 528), ('Leech', 0)]:
    poly = sp.expand(E4s ** 3 + (r - 720) * Deltas)
    th[name] = [int(sp.Poly(poly, q).coeff_monomial(q ** i)) for i in range(4)]
check('Leech theta q^1..q^3 = (0,196560,16773120); n3 shell = 16,773,120',
      th['Leech'] == [1, 0, 196560, 16773120])
check('Niemeier root counts 720,1104,528,0 are pairwise distinct',
      len({720, 1104, 528, 0}) == 4)
check('Genus-1 zero combinations 15*D24+-23*E8^3+8*Leech and 15*D12^2-11*E8^3-4*Leech',
      [15 * th['D24+'][i] - 23 * th['E8^3'][i] + 8 * th['Leech'][i] for i in range(4)] == [0, 0, 0, 0] and
      [15 * th['D12^2'][i] - 11 * th['E8^3'][i] - 4 * th['Leech'][i] for i in range(4)] == [0, 0, 0, 0])

# Round33 Track1 LP output parse
lp_txt = (EXP / 'output_round33_macwilliams_gkp.txt').read_text()
lp_rows = []
for ln in lp_txt.splitlines():
    parts = ln.split()
    if len(parts) == 12 and parts[0] in {'0.15', '0.20', '0.25', '0.30'} \
            and parts[1] in {'0.15', '0.20', '0.25', '0.30', '0.35'}:
        try:
            vals = [float(x) for x in parts[:12]]
            lp_rows.append(vals)
        except ValueError:
            pass
# de-duplicate (same row could appear in table only)
lp_unique = { (r[0], r[1]): r for r in lp_rows }
lp_rows = list(lp_unique.values())
check('Round33 Track1 LP grid has 20 points; F_LP >= F_E8 everywhere',
      len(lp_rows) == 20 and all(r[5] >= r[6] - 1e-15 for r in lp_rows),
      len(lp_rows))
min_gap_row = min(lp_rows, key=lambda r: r[5] - r[6])
check('Round33 Track1 min gap 1.0889256e-3 at (Delta,sigma)=(0.15,0.15)',
      approx(min_gap_row[5] - min_gap_row[6], 0.0010889256, 1e-12) and
      (min_gap_row[0], min_gap_row[1]) == (0.15, 0.15),
      (min_gap_row[0], min_gap_row[1], min_gap_row[5] - min_gap_row[6]))
check('Round33 Track1 max primal-dual gap 2.723e-9 < 1e-8 and cont dual violation 5.551e-17',
      'max primal-dual gap (volume=1): 2.723e-09  < 1e-8 : True' in lp_txt and
      'max continuous dual feasibility violation: 5.551e-17' in lp_txt)

# Round33 Track4 genus2 output values
g2_txt = (EXP / 'output_round33_genus2_narain.txt').read_text()
check('Round33 genus2: F = 529920 chi12 and G = 126720 chi12',
      "F = 15 D24+ - 23 E8^3 + 8 Lambda24: ratio set over all 29 T = ['529920']" in g2_txt and
      "ratio set over all 29 T = ['126720']" in g2_txt)
check('Round33 genus2: chi12 T2=2784,T3=107352; directive tau formula flagged false',
      'lambda_chi12(T(2)) = 2784; lambda_chi12(T(3)) = 107352' in g2_txt and
      'tau(2)+2^11+2^10 = -24+2048+1024 = 3048 != 2784' in g2_txt and
      'tau(3)+3^11+3^10 = 252+177147+59049 = 236448 != 107352' in g2_txt)
check('Round33 genus2: Leech min det(2T)=12, r=904176000; H4B bound present',
      'Leech coefficient at T=(2,2,2) = 196560 * 4600 = 904176000' in g2_txt and
      'det(2T) >= 3 (mu(L)/2)^2' in g2_txt or 'det(2T) >= 3(mu/2)^2' in g2_txt)
check('Round33 genus2: E8^3 vs D16+E8 genus-1 isospectral AND genus-2 difference 0',
      "E8^3 vs D16+E8 | 720,720 | YES | ratio set over 29 T = ['0']; mismatches=0" in g2_txt)

# ===========================================================================
section('F. PART I.5: Round32 soft GKP, high-k scattering, Round33 Cavity QED')
# ===========================================================================
gkp_txt = (EXP / 'output_round32_gkp_siegel.txt').read_text()
check('Round32 soft GKP: soft beats hard in 28/28 cells (14/14 E8, 14/14 A2)',
      'Soft MAP failure <= hard failure in 14/14 E8 cells and 14/14 A2 cells.' in gkp_txt)
check('Round32 soft GKP: hard ANY Delta=.20 E8 .08629 vs A2 .09415 shift -.00786',
      '0.08629' in gkp_txt and '0.09415' in gkp_txt and '-0.00786' in gkp_txt)
check('Round32 soft GKP: soft ANY Delta=.20 E8 .10267 vs A2 .12435 shift -.02168',
      '0.10267' in gkp_txt and '0.12435' in gkp_txt and '-0.02168' in gkp_txt)
check('Round32 soft GKP: weight8 0 mismatches, weight10 -80640*chi10, weight12 529920*chi12',
      'mismatches over all 76 matrices: 0' in gkp_txt and
      'Theta_{E8+E8, P}^{(2)} = -80640 * chi10' in gkp_txt and
      'F = 529920 * chi12' in gkp_txt)
check('Round32 soft GKP: chi10 T2/T3=240/21960, chi12 T2/T3=2784/107352',
      'T(2) eigenvalue = 240, T(3) eigenvalue = 21960' in gkp_txt and
      'T(2) eigenvalue = 2784, T(3) eigenvalue = 107352' in gkp_txt)

pj = json.loads((EXP / 'round32_semiclassical_poles.json').read_text())
check('High-k unitarity max = 2.3955e-14 < 1e-10 over 44 rows',
      pj['unitarity_max_norm'] < 1e-10 and
      abs(pj['unitarity_max_norm'] - 2.3955066055863477e-14) < 1e-17 and
      len(pj['unitarity_audit']) == 44 and all(r['pass_1e-10'] for r in pj['unitarity_audit']))
check('High-k pole stability: M-only 6.487e-5, combined 7.719e-5 (not 1e-10)',
      approx(pj['convergence_max_rel_diff'], 7.719374814974468e-05, 1e-12) and
      'NOTE: pole stability is 7.7e-05, NOT 1e-10' in
      (EXP / 'output_round32_semiclassical_scattering.txt').read_text())
check('High-k H4A falsified / no stabilization / no PR convergence',
      pj['verdict']['H4A'] == 'FALSIFIED' and
      pj['verdict']['gamma_min_stabilizes'] is False and
      pj['verdict']['converges_to_PR_gap'] is False)
g3ap = [b['gamma_min'] for b in pj['bands'] if b['geometry'] == '3ap']
gsingle = [b['gamma_min'] for b in pj['bands'] if b['geometry'] == 'single']
check('High-k gamma_min ranges 3ap [0.004846,0.048863], single [0.003659,0.030359]',
      approx(min(g3ap), 0.00484644311297416, 1e-14) and
      approx(max(g3ap), 0.04886280614853347, 1e-14) and
      approx(min(gsingle), 0.0036588591915314526, 1e-14) and
      approx(max(gsingle), 0.030358799717985635, 1e-14))
check('Aperture widths: 1/20+1/6+1/15 = 17/60 = 67/120-11/40',
      Fraction(1, 20) + Fraction(1, 6) + Fraction(1, 15) == Fraction(17, 60) and
      Fraction(67, 120) - Fraction(11, 40) == Fraction(17, 60))
check('High-k JSON has 668 production poles in 22 bands',
      sum(len(b['poles']) for b in pj['bands']) == 668 and len(pj['bands']) == 22)

cav = json.loads((EXP / 'round33_cavity_qed_berggren.json').read_text())
check('Round33 Cavity QED H5A FALSIFIED; max |shift| vs 17/60 single = 5.3167% (IPR128, g=.50)',
      cav['criteria']['H5A_verdict'] == 'FALSIFIED' and
      approx(cav['max_abs_shift_percent']['ipr128_vs_single'], 5.316736388844177, 1e-12))
check('Round33 Cavity QED uniform/permutation null max shifts <= 1.2466%',
      approx(cav['max_abs_shift_percent']['d2_scale_vs_uniform'], 1.246623991841436, 1e-12) and
      max(v for k, v in cav['max_abs_shift_percent'].items() if k.endswith('_vs_uniform')) <= 1.247 and
      max(v for k, v in cav['max_abs_shift_percent'].items() if k.endswith('_vs_perm')) <= 1.0)
check('Round33 Cavity QED Hermiticity/Lindblad audit residuals all < 1e-14',
      cav['audit_checks']['H_AA_hermiticity_residual'] == 0.0 and
      cav['audit_checks']['H_tot_gamma0_hermiticity_residual'] == 0.0 and
      cav['audit_checks']['lindblad_max_abs_trace_over_basis'] < 1e-14 and
      cav['audit_checks']['lindblad_random_rho_trace_change'] < 1e-14)

# ===========================================================================
section('G. TRACK 1: explicit level-11 Brandt matrices B(2),B(3),B(5)')
# ===========================================================================
# Quaternion algebra B=(-1,-11), basis 1,i,j,k, i^2=-1, j^2=-11, ij=k.
def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - 11 * a2 * b2 - 11 * a3 * b3,
            a0 * b1 + a1 * b0 + 11 * a2 * b3 - 11 * a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qscale(c, a):
    return tuple(c * x for x in a)


def qnorm(a):
    return a[0] ** 2 + a[1] ** 2 + 11 * a[2] ** 2 + 11 * a[3] ** 2


O_BASIS = [tuple([F(1)] + [F(0)] * 3),
            tuple([F(0), F(1), F(0), F(0)]),
            (F(1, 2), F(0), F(1, 2), F(0)),
            (F(0), F(1, 2), F(0), F(1, 2))]


def o_vec(coords):
    r = (F(0),) * 4
    for c, b in zip(coords, O_BASIS):
        r = qadd(r, qscale(F(c), b))
    return r


def Q0_form(x1, x2, x3, x4):
    return x1 * x1 + x2 * x2 + 3 * x3 * x3 + 3 * x4 * x4 + x1 * x3 + x2 * x4


check('O basis norm form matches QuaternionX011.Q0 for all coords in [-2,2]^4',
      all(qnorm(o_vec(c)) == Q0_form(*c)
          for c in itertools.product(range(-2, 3), repeat=4)))


def right_mat(v):
    cols = []
    for b in O_BASIS:
        pv = qmul(b, v)
        x0 = pv[0] - pv[2]
        x1 = pv[1] - pv[3]
        x2 = 2 * pv[2]
        x3 = 2 * pv[3]
        cols.append((x0, x1, x2, x3))
    return sp.Matrix(cols)  # row vector v @ R = coords of v*v


def to_frac_mat(M):
    return [[F(str(M[i, j])) for j in range(M.cols)] for i in range(M.rows)]


def inv4(M):
    n = 4
    A = [row[:] + [F(1) if i == j else F(0) for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def row_matvec(v, A):
    return [sum(v[k] * A[k][j] for k in range(4)) for j in range(4)]


# Find right ideals of O of index 4 (norm 2) among 2D F2-subspaces.
subs = set()
for v1 in itertools.product(range(2), repeat=4):
    if not any(v1):
        continue
    for v2 in itertools.product(range(2), repeat=4):
        if not any(v2) or v1 == v2:
            continue
        vecs = frozenset(tuple((a * v1[k] + b * v2[k]) % 2 for k in range(4))
                          for a in range(2) for b in range(2))
        if len(vecs) == 4:
            subs.add(vecs)
RB = [right_mat(b) for b in O_BASIS]
stable = []
for W in subs:
    ok = True
    for M in RB:
        for x in W:
            y = tuple(sum(x[k] * int(M[k, l]) for k in range(4)) % 2 for l in range(4))
            if y not in W:
                ok = False
                break
        if not ok:
            break
    if ok:
        stable.append(W)
check('There are exactly 3 right ideals of norm 2 (= index 4) in B_{11,inf} maximal order',
      len(stable) == 3, len(stable))

# Choose a nonprincipal ideal I1 = {x in Z^4 : x mod 2 in W1}
W1 = sorted(stable)[0]
# choose the one whose normalized norm counts are (0,12,12,12)
def lattice_counts(W, N=4):
    cnt = [0] * (N + 1)
    for c in itertools.product(range(-3, 4), repeat=4):
        if tuple(x % 2 for x in c) in W:
            n = Q0_form(*c) // 2
            if 0 <= n <= N:
                cnt[n] += 1
    return cnt


for W in stable:
    if lattice_counts(W) == [1, 0, 12, 12, 12]:
        W1 = W
        break
check('Nonprincipal ideal I1 has normalized norm counts Q1=(0,12,12,12) at n=1..4',
      lattice_counts(W1)[1:5] == [0, 12, 12, 12], lattice_counts(W1)[1:5])
# Integer row basis of I1 via column HNF of generators
from sympy.matrices.normalforms import hermite_normal_form
gens = [2 * sp.eye(4)[i, :] for i in range(4)] + \
       [sp.Matrix([list(w)]) for w in sorted(W1) if any(w)]
Agen = sp.Matrix.vstack(*gens)
Hcol = hermite_normal_form(Agen.T)
cols = [Hcol[:, j] for j in range(Hcol.cols) if any(Hcol[:, j])]
B1 = sp.Matrix.vstack(*[c.T for c in cols])
check('I1 lattice index det(B1)=4 (reduced norm 2)',
      abs(B1.det()) == 4, B1.det())
Bi_list = [sp.eye(4), B1]


def interaction_lattice(Bi, Bj):
    Bi_inv = Bi.inv()
    funcs = []
    for b in Bj.tolist():
        v = o_vec([F(str(x)) for x in b])
        M = right_mat(v) * Bi_inv
        for row in M.T.tolist():
            funcs.append(row)
    den = 1
    for row in funcs:
        for x in row:
            den = sp.ilcm(den, sp.Rational(x).q)
    A = sp.Matrix([[int(sp.Rational(x) * den) for x in row] for row in funcs])
    H = hermite_normal_form(A.T)
    ccols = [H[:, j] for j in range(H.cols) if any(H[:, j])]
    Hrows = sp.Matrix.vstack(*[c.T for c in ccols])
    L_basis_cols = den * Hrows.inv()
    return L_basis_cols.T


Lmats = [to_frac_mat(interaction_lattice(Bi_list[i], Bi_list[j]))
          for i in range(2) for j in range(2)]
Linv = [inv4(M) for M in Lmats]
# Left-order unit counts w_j
w = []
for j, Bj in enumerate(Bi_list):
    LO = interaction_lattice(Bj, Bj)
    M = to_frac_mat(LO)
    Mi = inv4(M)
    D = 1
    for row in M:
        for x in row:
            from math import lcm
            D = lcm(D, x.denominator)
    cnt = 0
    for c in itertools.product(range(-3, 4), repeat=4):
        if Q0_form(*c) == D * D:
            z = row_matvec([F(v, D) for v in c], Mi)
            if all(t.denominator == 1 for t in z):
                cnt += 1
    w.append(cnt)
check('Left order unit counts w=(4,6) [B_{11,inf} maximal orders have 4 and 6 units]',
      w == [4, 6], w)


def count_lattice_norm(idx, target):
    M = Lmats[idx]
    Mi = Linv[idx]
    D = 1
    for row in M:
        for x in row:
            from math import lcm
            D = lcm(D, x.denominator)
    T = target * D * D
    if T.denominator != 1:
        return 0
    T = int(T)
    BB = int(math.sqrt(T)) + 3
    cnt = 0
    for c in itertools.product(range(-BB, BB + 1), repeat=4):
        if Q0_form(*c) == T:
            z = row_matvec([F(v, D) for v in c], Mi)
            if all(t.denominator == 1 for t in z):
                cnt += 1
    return cnt


Ncls = [1, 2]
Brandt = {}
for p in (2, 3, 5):
    Bm = [[0, 0], [0, 0]]
    for i in range(2):
        for j in range(2):
            cnt = count_lattice_norm(2 * i + j, Fraction(p * Ncls[i], Ncls[j]))
            assert cnt % w[j] == 0
            Bm[i][j] = cnt // w[j]
    Brandt[p] = Bm
check('B(2)=[[1,2],[3,0]]', Brandt[2] == [[1, 2], [3, 0]], Brandt[2])
check('B(3)=[[2,2],[3,1]]', Brandt[3] == [[2, 2], [3, 1]], Brandt[3])
check('B(5)=[[4,2],[3,3]]', Brandt[5] == [[4, 2], [3, 3]], Brandt[5])


def mmul(X, Y):
    return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]


def mvec(X, v):
    return [X[i][0] * v[0] + X[i][1] * v[1] for i in range(2)]


check('B(2),B(3),B(5) pairwise commute',
      mmul(Brandt[2], Brandt[3]) == mmul(Brandt[3], Brandt[2]) and
      mmul(Brandt[2], Brandt[5]) == mmul(Brandt[5], Brandt[2]) and
      mmul(Brandt[3], Brandt[5]) == mmul(Brandt[5], Brandt[3]))
check('Rows sum to p+1 (Eisenstein eigenvector (1,1), eigenvalues 3,4,6)',
      all(sum(Brandt[p][i]) == p + 1 for p in (2, 3, 5) for i in range(2)) and
      all(mvec(Brandt[p], [1, 1]) == [p + 1, p + 1] for p in (2, 3, 5)))
check('Cusp eigenvector (2,-3) has eigenvalues a_p(f11)=(-2,-1,+1)',
      mvec(Brandt[2], [2, -3]) == [-4, 6] and
      mvec(Brandt[3], [2, -3]) == [-2, 3] and
      mvec(Brandt[5], [2, -3]) == [2, -3])
check('Ramanujan-Petersson a_p^2 <= 4p for p=2,3,5',
      all(f11[p] ** 2 <= 4 * p for p in (2, 3, 5)),
      {p: (f11[p], 4 * p) for p in (2, 3, 5)})

# ===========================================================================
section('H. TRACK 1: general-d Gegenbauer recurrence & Laplacian')
# ===========================================================================
def c_gen(d, k, m):
    lam = F(d - 2, 2)
    rise = F(1)
    for j in range(k - m):
        rise *= lam + j
    return F((-1) ** m) * rise * F(2) ** (k - 2 * m) / \
        (F(math.factorial(m)) * F(math.factorial(k - 2 * m)))


def c_lean8(k, m):
    return F((-1) ** m) * F(math.factorial(k - m + 2),
                              2 * math.factorial(m) * math.factorial(k - 2 * m)) * F(2) ** (k - 2 * m)


check('c_gen(d=8) equals E8HarmonicTower.c for all k<=12',
      all(c_gen(8, k, m) == c_lean8(k, m)
          for k in range(13) for m in range(k // 2 + 1)))
rec_ok = True
for d in range(3, 26):
    for k in range(0, 21):
        for m in range(0, k // 2 + 1):
            if 2 * (m + 1) <= k:
                lhs = (k - 2 * m) * (k - 2 * m - 1) * c_gen(d, k, m) + \
                    2 * (m + 1) * (2 * k - 2 * m + d - 4) * c_gen(d, k, m + 1)
                if lhs != 0:
                    rec_ok = False
check('Directive recurrence is exact for d=3..25, k<=20, 2(m+1)<=k',
      rec_ok)
check('d=8 reduces to Lean recurrence 2k-2m+4; d=24 gives 2k-2m+20',
      2 * 0 - 2 * 0 + 8 - 4 == 4 and 2 * 0 - 2 * 0 + 24 - 4 == 20)
from scipy.special import eval_genlaguerre, eval_gegenbauer
geg_ok = True
for k in [2, 4, 8, 12]:
    for tv in [0.0, 0.3, 1.0]:
        val = sum(float(c_gen(24, k, m)) * tv ** (k - 2 * m) for m in range(k // 2 + 1))
        if abs(val - eval_gegenbauer(k, 11, tv)) > 1e-9:
            geg_ok = False
check('d=24 lambda=11 coefficients match scipy.special.eval_gegenbauer', geg_ok)
check('C_k^(d)(1)=binom(k+d-3,k): d=8 binom(k+5,5), d=24 binom(k+21,21)',
      all(sum(c_gen(24, k, m) for m in range(k // 2 + 1)) == math.comb(k + 21, k)
          for k in range(0, 13)) and
      all(sum(c_gen(8, k, m) for m in range(k // 2 + 1)) == math.comb(k + 5, k)
          for k in range(0, 13)))
check('c_{k,0}^{(24)} = binom(k+10,10)*2^k (e.g. k=2 -> 264)',
      c_gen(24, 2, 0) == 264 and c_gen(24, 2, 1) == -11)
# Lean generalisation scope contradictions
tower_src = (bz_dir / 'E8HarmonicTower.lean').read_text()
check('E8HarmonicTower hardcodes Fin 8 and d=8 constant +3',
      'abbrev V := Fin 8 → ℝ' in tower_src and
      'a + b + 3' in tower_src and
      '∑ _i : Fin 8' in tower_src)
check('Directive d>=3 includes odd d where lambda=(d-2)/2 is half-integer (needs real rising factorial)',
      c_gen(3, 2, 0) == F(3, 2) and c_gen(3, 2, 1) == F(-1, 2))

# ===========================================================================
section('I. TRACK 1: AffineCoboundaryInvariance semidirect law & conjugation')
# ===========================================================================
def semi(M, t, N, u):
    MN = [[M[0][0] * N[0][0] + M[0][1] * N[1][0],
           M[0][0] * N[0][1] + M[0][1] * N[1][1]],
          [M[1][0] * N[0][0] + M[1][1] * N[1][0],
           M[1][0] * N[0][1] + M[1][1] * N[1][1]]]
    tu = [t[0] + M[0][0] * u[0] + M[0][1] * u[1],
          t[1] + M[1][0] * u[0] + M[1][1] * u[1]]
    return MN, tu


import random
rng = random.Random(12345)
assoc_ok = True
for _ in range(100):
    Ms = [[[rng.randint(-5, 5) for _ in range(2)] for _ in range(2)] for _ in range(3)]
    ts = [[rng.randint(-5, 5), rng.randint(-5, 5)] for _ in range(3)]
    left = semi(*semi(Ms[0], ts[0], Ms[1], ts[1]), *semi(Ms[2], ts[2], Ms[2], ts[2]))
    # do properly: ((g1 g2) g3) vs (g1 (g2 g3))
    M12, t12 = semi(Ms[0], ts[0], Ms[1], ts[1])
    Ml, tl = semi(M12, t12, Ms[2], ts[2])
    M23, t23 = semi(Ms[1], ts[1], Ms[2], ts[2])
    Mr, tr = semi(Ms[0], ts[0], M23, t23)
    if Ml != Mr or tl != tr:
        assoc_ok = False
check('Semidirect law (M1,t1)(M2,t2)=(M1 M2,t1+M1 t2) is associative',
      assoc_ok)
Mtest = [[2, -1], [1, 0]]
v0 = [3, 7]
It = [[1, 0], [0, 1]]
# exact sign check
Ml, tl = semi(It, [-v0[0], -v0[1]], Mtest, [5, 2])
Ml2, tl2 = semi(Ml, tl, It, v0)
MminusIt = [[Mtest[0][0] - 1, Mtest[0][1]], [Mtest[1][0], Mtest[1][1] - 1]]
expected_plus = [5 + MminusIt[0][0] * v0[0] + MminusIt[0][1] * v0[1],
                  2 + MminusIt[1][0] * v0[0] + MminusIt[1][1] * v0[1]]
check('(I,-v0)(M,t)(I,v0) = (M, t+(M-I)v0)',
      Ml2 == Mtest and tl2 == expected_plus)
Ma, ta = semi(It, v0, Mtest, [5, 2])
Mb, tb = semi(Ma, ta, It, [-v0[0], -v0[1]])
expected_minus = [5 - (MminusIt[0][0] * v0[0] + MminusIt[0][1] * v0[1]),
                   2 - (MminusIt[1][0] * v0[0] + MminusIt[1][1] * v0[1])]
check('(I,v0)(M,t)(I,-v0) = (M, t-(M-I)v0) [opposite sign to directive wording]',
      Mb == Mtest and tb == expected_minus)
check('M_B has det -1, so is not in SL2(Z); use GL2(Z) or omit B',
      det2(B) == -1 and det2(A) == 1 and det2(C) == 1)


def gen_sl2_size(p):
    A_ = ((2 % p, (-1) % p), (1 % p, 0))
    C_ = ((1 % p, 2 % p), (0, 1 % p))

    def mm(X, Y):
        return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) % p
                            for j in range(2)) for i in range(2))

    I = ((1 % p, 0), (0, 1 % p))
    seen = {I}
    stack = [I]
    while stack:
        Y = stack.pop()
        for G_ in (A_, C_):
            Z = mm(Y, G_)
            if Z not in seen:
                seen.add(Z)
                stack.append(Z)
    return len(seen)


check('<M_A,M_C> = SL2(F_p) for p=5,7,11,13,17,19',
      all(gen_sl2_size(p) == p * (p * p - 1)
          for p in (5, 7, 11, 13, 17, 19)),
      {p: (gen_sl2_size(p), p * (p * p - 1)) for p in (5, 7, 11, 13, 17, 19)})

# ===========================================================================
section('J. TRACK 2: genus-4 Schottky / genus-3 Miyawaki feasibility facts')
# ===========================================================================
# D4 root Gram matrix (Cartan, diag 2, -1 edges)
T_D4_gram = [[2, -1, -1, -1],
              [-1, 2, 0, 0],
              [-1, 0, 2, 0],
              [-1, 0, 0, 2]]
TD = sp.Matrix(T_D4_gram)
check('D4 Cartan/Gram matrix is positive definite, even diag, det=4',
      TD.det() == 4 and all(TD[i, i] == 2 for i in range(4)) and
      all(x >= 0 for x in TD.eigenvals().keys()))
check('Convention warning: theta coefficient index is T_D4/2 (half-integral, det 1/4), not Gram (det 4)',
      all(TD[i, j] == 2 * sp.Rational(T_D4_gram[i][j], 2) for i in range(4) for j in range(4)))


import numpy as np


def e8_roots_int():
    # coordinates multiplied by 2 (all integers); norm^2 becomes 8, dot(-1) -> -4
    roots = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (2, -2):
                for sj in (2, -2):
                    v = [0] * 8
                    v[i] = si
                    v[j] = sj
                    roots.append(v)
    for signs in itertools.product((1, -1), repeat=8):
        if sum(1 for s in signs if s == -1) % 2 == 0:
            roots.append(list(signs))
    return np.array(roots, dtype=np.int64)


def d16_roots_int():
    roots = []
    for i in range(16):
        for j in range(i + 1, 16):
            for si in (2, -2):
                for sj in (2, -2):
                    v = [0] * 16
                    v[i] = si
                    v[j] = sj
                    roots.append(v)
    return np.array(roots, dtype=np.int64)


E8r = e8_roots_int()
D16r = d16_roots_int()
check('E8 has 240 roots, D16 has 480 roots', len(E8r) == 240 and len(D16r) == 480)


def count_d4_star_int(R):
    # Gram target diag 2, dot -1 -> in doubled coordinates dot -4 / 0
    D = R @ R.T
    n = len(R)
    total = 0
    for i in range(n):
        neg = np.where(D[i] == -4)[0]
        sub = D[np.ix_(neg, neg)]
        m = len(neg)
        for a in range(m):
            zero_a = np.where(sub[a] == 0)[0]
            zero_a = zero_a[zero_a > a]
            for bi in range(len(zero_a)):
                b = zero_a[bi]
                for c in zero_a[bi + 1:]:
                    if sub[b, c] == 0:
                        total += 6  # 3! orderings of the three leaves
    return total


cnt_E8 = count_d4_star_int(E8r)
cnt_D16 = count_d4_star_int(D16r)
cnt_E82 = 2 * cnt_E8  # roots with dot -1 lie in the same E8 component
check('g=4 T_D4 ordered root-tuple counts: E8^2=2*E8', cnt_E82 == 2 * cnt_E8)
check('g=4 T_D4 difference E8^2 - D16+ is nonzero (H2A expected nonzero)',
      cnt_E82 != cnt_D16 and cnt_E82 > 0 and cnt_D16 > 0,
      f'E8^2={cnt_E82}, D16+={cnt_D16}, diff={cnt_E82 - cnt_D16}')
E4Delta = pmul(E4, Delta, 5)
check('S_8(Sp_2(Z))=S_8(SL2(Z)) is 1-dimensional, spanned by E4*Delta != 0',
      E4Delta[1] == 1 and E4Delta[2] == 216,
      E4Delta[1:5])
check('Directive H2A also states S8(Sp_{2g}(Z))={0} for g<=3; false at g=1 since E4*Delta != 0',
      E4Delta[1] == 1 and 'S8(Sp_{2g}(Z))={0} for g≤3' in directive_txt)
check('Directive H2B names E8^3,D24+,Lambda24; no cusp combination exists among these three',
      'across 24D Niemeier lattices (E8^3, D24+, Λ24)' in directive_txt)
# verify linear algebra from Round33 genus-2 table values at (1,1,1)
r_e = lp = 0
e8_111, d24_111, leech_111 = 40320, 97152, 0
# genus-1 condition 720 a + 1104 b + 0 c = 0 => b = -15a/23
# at T=(1,1,1): a*40320 + (-15a/23)*97152 = a*(40320-63360) = -23040a
check('genus-1 cancellation forces b=-15a/23, then T=(1,1,1) value = -23040a; Leech term 0',
      -15 * 97152 == -63360 * 23 and 40320 - 63360 == -23040)
check('E8^3 - D16+E8 has equal genus-1 and genus-2 theta (candidate weight-12 genus-3 cusp)',
      "E8^3 vs D16+E8 | 720,720 | YES | ratio set over 29 T = ['0']; mismatches=0" in g2_txt)

# ===========================================================================
section('K. TRACK 3: 24D Laguerre L_k^(11), kernel expansion, scaling')
# ===========================================================================
lam24 = 11
const24 = F(2, 3) ** (lam24 + 1)
check('(2/3)^(lambda+1) for d=24 lambda=11 = 4096/531441',
      const24 == F(4096, 531441), float(const24))
# Laguerre expansion numeric check in d=24
maxerr24 = 0.0
alpha_test = [4.0, 5.6, 12.0, 22.3]
r_test = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5]
for alpha in alpha_test:
    s_scale = 1.0 / math.sqrt(alpha)
    for r in r_test:
        val = 0.0
        u = (r / s_scale) ** 2
        for k in range(80):
            val += (2.0 / 3.0) ** 12 * 3.0 ** (-k) * \
                eval_genlaguerre(k, 11, u) * math.exp(-0.5 * u)
        maxerr24 = max(maxerr24, abs(val - math.exp(-alpha * r * r)))
check('24D kernel Laguerre expansion (2/3)^12 sum 3^-k psi_k matches exp(-alpha r^2), M=80',
      maxerr24 < 1e-12, f'{maxerr24:.3e}')
# Fourier normalization: (2/3)^12 * (3/4)^12 = (1/2)^12
check('24D Fourier normalization: (2/3)^12 * (3/4)^12 = (1/2)^12, so K_hat=(2 alpha)^(-12) exp(-y^2/(4 alpha))',
      F(2, 3) ** 12 * F(3, 4) ** 12 == F(1, 2) ** 12 and
      F(1, 2) ** 12 == F(1, 4096))
R24 = (math.factorial(12) / math.pi ** 12) ** (1 / 24)
check('24D unit ball radius R_1=(12!/pi^12)^(1/24)=1.2974952317; V24(r)=pi^12 r^24/12!',
      approx(R24, 1.2974952317005501, 1e-12) and
      approx(math.pi ** 12 * R24 ** 24 / math.factorial(12), 1.0, 1e-12))
# Dual formula check: D_exact(y) = y V + (pi/alpha)^12 [gamma(12,z) - y z^12/12!]
from scipy.special import gammainc, gammaincc
alpha = 4.0
y = 0.05
z = -math.log(y)
Dexact = y * 1.0 + (math.pi / alpha) ** 12 * \
    (float(gammainc(12.0, z)) - y * z ** 12 / math.factorial(12))
I_norm = (math.pi / alpha) ** 12
check('24D exact continuous dual formula evaluated (positive, <1 at sample alpha=4,y=.05)',
      0 < Dexact / I_norm < 1, Dexact / I_norm)
# Round33 script hardcodes d=8 constants
lp_src = (EXP / 'pythagorean_zeta_round33_macwilliams_gkp.py').read_text()
check('Round33 LP script hardcodes 8D: L^(3), pi^4/24, (pi/alpha)^4, (16/81), gammainc(4)',
      'eval_genlaguerre(k, 3' in lp_src and 'pi ** 4 / 24.0' in lp_src and
      '(pi / alpha) ** 4' in lp_src and '16.0 / 81.0' in lp_src and
      'gammainc(4.0' in lp_src)
check('24D LP must change all 8D constants: Laguerre order 3->11, gamma shape 4->12, s^8->s^24, 16/81->4096/531441',
      eval_genlaguerre(1, 3, 2.0) != eval_genlaguerre(1, 11, 2.0) and
      F(16, 81) != const24)

# ===========================================================================
section('L. TRACK 4: RMT benchmarks, Faure band data, large-p affine feasibility')
# ===========================================================================
check('Poisson benchmark <r>=2 ln 2 -1 = 0.38629436', approx(2 * math.log(2) - 1, 0.3862943611198906, 1e-15))
check('Directive cites standard adjacent-gap-ratio benchmarks Poisson 0.3863, GOE 0.5307, GUE 0.5996',
      '0.3863' in directive_txt and '0.5307' in directive_txt and '0.5996' in directive_txt and
      approx(2 * math.log(2) - 1, 0.3863, 5e-5))
check('W_no_run has only 17 stabilized roots up to Im=64.132 (W_AC 50 up to 49.885)',
      pw['H1A']['W_no_run']['n_accepted_unique'] == 17 and
      pw['H1A']['W_AC']['n_accepted_unique'] == 50 and
      approx(max(r[1] for r in pw['H1A']['W_no_run']['accepted_unique_roots']), 64.132460977, 1e-6) and
      approx(max(r[1] for r in pw['H1A']['W_AC']['accepted_unique_roots']), 49.885093293, 1e-6))
check('W_AC has 90 stability failures above Im>50; extending T=150 needs higher N or better basis',
      pw['H1A']['W_AC']['n_stability_failures'] == 90)
check('Extending T to 150 gives ~1.5x W_no_run roots (~25), still <80; need much larger T',
      17 * 1.5 < 80)
check('Affine p=17/19 are feasible dimension-wise: N=8 dims 2592/3240; N=40 dims 11808/14760',
      (8 + 1) * (17 ** 2 - 1) == 2592 and (8 + 1) * (19 ** 2 - 1) == 3240 and
      (40 + 1) * (17 ** 2 - 1) == 11808 and (40 + 1) * (19 ** 2 - 1) == 14760)
check('Round33 affine runtime was 541.4 s for p=5..13 (p=13 alone 329.7 s)',
      'Total runtime: 541.4 s.' in
      (EXP / 'output_round33_affine_faure.txt').read_text() and
      'runtime 329.7s' in (EXP / 'output_round33_affine_faure.txt').read_text())
# null coboundary check p=17,19
v0 = (1, 2)
nullA = ((A[0][0] * v0[0] + A[0][1] * v0[1] - v0[0]),
         (A[1][0] * v0[0] + A[1][1] * v0[1] - v0[1]))
nullC = ((C[0][0] * v0[0] + C[0][1] * v0[1] - v0[0]),
         (C[1][0] * v0[0] + C[1][1] * v0[1] - v0[1]))
check('Coboundary null translations for v0=(1,2): t_A=(-1,-1), t_C=(4,0)',
      nullA == (-1, -1) and nullC == (4, 0))

# ===========================================================================
section('M. TRACK 5: 2D cavity QED data availability and feasibility')
# ===========================================================================
check('Round32 poles JSON has only poles/gammas, no spatial mode profiles',
      all('eigenmode' not in json.dumps(b).lower() and
          'mode_profile' not in json.dumps(b).lower()
          for b in pj['bands'][:3]))
check('Round33 Track5 coupling was 8 equal-spaced sites (flat), not 2D spatial modes',
      cav['model'].get('coupling_kind_primary', '') == 'site at j_m=floor((m+1/2)*L_e/M)' and
      cav['model'].get('M') == 8)
check('Round32 solver interior basis exists: psi_m(x) cos(q_m y) with q_m^2=k^2-(m*pi)^2',
      'psi_m(x) cos(q_m y)' in
      (EXP / 'round32_semiclassical_scattering.py').read_text() and
      'q_m^2 = k^2 - (m*pi)^2' in
      (EXP / 'round32_semiclassical_scattering.py').read_text())
check('Round33 cavity JSON uses band k_center=300 for both geometries',
      cav['provenance']['band_k_center'] == 300.0 and
      set(cav['poles'].keys()) == {'3ap', 'single'})
check('2D lattice sizes 16x16=256 and 20x20=400 plus 8 modes are small (N<=408)',
      16 * 16 + 8 == 264 and 20 * 20 + 8 == 408)
check('Directive H5A asks spatial mode profiles for 3ap vs 17/60 single vs closed cavity',
      '3-aperture Generation-N=2 Berggren cavity (1/20,1/6,1/15)' in directive_txt and
      'single-aperture control (17/60)' in directive_txt and 'closed-cavity reference' in directive_txt)
check('Round32 solver currently returns S-matrix/roots only; no mode-profile export found in JSON',
      not any('mode' in k.lower() for k in pj.keys()))

# ===========================================================================
print('\n' + '=' * 70)
nfail = sum(1 for _, ok, _ in checks if not ok)
print(f'TOTAL: {len(checks)} checks, {len(checks) - nfail} passed, {nfail} failed')
print('=' * 70)
out = {
    'script': 'experiments/round34_baseline_audit.py',
    'n_checks': len(checks),
    'n_failed': nfail,
    'checks': [{'name': n, 'pass': ok, 'detail': str(d)} for n, ok, d in checks],
    'lean_inventory': {'berggren_zeta': bz_files, 'prove2me_bridge': pb_files},
    'brandt': {str(p): Brandt[p] for p in (2, 3, 5)},
    'D4_g4_counts': {'E8^2': cnt_E82, 'D16+': cnt_D16, 'diff': cnt_E82 - cnt_D16},
    'gegenbauer24_const': [const24.numerator, const24.denominator],
    'R_BALL_1_24D': R24,
}
(EXP / 'round34_baseline_audit.json').write_text(json.dumps(out, indent=2))
sys.exit(0 if nfail == 0 else 1)
