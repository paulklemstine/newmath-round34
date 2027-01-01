#!/usr/bin/env python3
"""Round 34 mandatory audit: Track 1 Lean, Track 2 genus4/3, Track 3 24D LP, Track 4 RMT/affine, Track 5 2D QED."""
import json, math, re, subprocess, sys
from pathlib import Path

ROOT=Path('/home/raver1975/newmath'); EXP=ROOT/'experiments'; L=ROOT/'lean'
checks=[]
def check(name,cond,detail=''):
    checks.append((name,bool(cond),detail))
    print(('PASS' if cond else 'FAIL'),'-',name,(': '+str(detail) if detail else ''),flush=True)

# 0. required files
req=['round34/baseline-audit.md','round34/lean-track1.md','round34/track2-genus34-schottky.md',
     'round34/track3-leech-macwilliams.md','round34/track4-faure-rmt.md','round34/track5-cavity-qed-2d.md',
     'experiments/round34_baseline_audit.py','experiments/output_round34_baseline_audit.txt',
     'experiments/pythagorean_zeta_round34_genus34_schottky.py','experiments/output_round34_genus34_schottky.txt',
     'experiments/pythagorean_zeta_round34_leech_macwilliams.py','experiments/output_round34_leech_macwilliams.txt',
     'experiments/pythagorean_zeta_round34_faure_rmt.py','experiments/output_round34_faure_rmt.txt',
     'experiments/round34_faure_rmt.json','experiments/round34_cavity_qed_2d_ldos.py',
     'experiments/output_round34_cavity_qed_2d_ldos.txt','experiments/round34_cavity_qed_2d_ldos.json',
     'lean/berggren-zeta/BerggrenZeta/BrandtHeckeCommutativity.lean',
     'lean/berggren-zeta/BerggrenZeta/Gegenbauer24DTower.lean',
     'lean/prove2me-bridge/Prove2meBridge/AffineCoboundaryInvariance.lean']
for f in req: check('exists '+f,(ROOT/f).exists())

# 1. Track 2 genus 4/3 exact counts
print('\n=== TRACK 2: genus-4 Schottky / genus-3 Miyawaki ===')
o2=(EXP/'output_round34_genus34_schottky.txt').read_text()
check('g=1 nonzero differences = 0', 'g=1 tested=1, nonzero differences=0' in o2)
check('g=2 nonzero differences = 0', 'g=2 tested=5, nonzero differences=0' in o2)
check('g=3 nonzero differences = 0', 'g=3 (27 matrices above): nonzero differences=0' in o2)
check('extended g=3 125 matrices nonzero differences = 0',
      'Extended g=3 test over all (a,b,c) in {-2,-1,0,1,2}^3: tested=125, nonzero differences=0' in o2)
check('g=4 D4 difference 5,160,960 present', '5160960' in o2 and '7257600' in o2 and '2096640' in o2)
check('published ratios 1,-1,2,6,-12,40 matched and True',
      'ratios 1,-1,2,6,-12,40' in o2 and 'All published ratios matched: True' in o2)
check('H2B 529920 and 37094400 present', '529920' in o2 and '37094400' in o2)

# 2. Track 3 24D Leech LP
print('\n=== TRACK 3: 24D Leech MacWilliams LP ===')
o3=(EXP/'output_round34_leech_macwilliams.txt').read_text()
grid=[]
for line in o3.splitlines():
    toks=line.split()
    if len(toks)==11:
        try: vals=[float(x) for x in toks]
        except ValueError: continue
        if 0.1<=vals[0]<=0.31 and 0.1<=vals[1]<=0.36 and 0.0<vals[2]<1.0 and 0.0<=vals[3]<=1.0000001:
            grid.append(vals)
check('20-point 24D grid parsed', len(grid)==20, len(grid))
if grid:
    check('F_LP24 >= F_Lambda24 at every grid point', all(r[3]>=r[4] for r in grid),
          min(r[3]-r[4] for r in grid))
    check('eps_gap24 = F_LP24-F_Lambda24 to 1e-9', all(abs((r[3]-r[4])-r[5])<1e-9 for r in grid))
    check('min margin = 4.49513e-5', abs(min(r[3]-r[4] for r in grid)-4.49513e-5)<1e-9,
          min(r[3]-r[4] for r in grid))
check('max primal-dual gap unnormalized 5.768e-17 < 1e-8',
      'max primal-dual gap (unnormalized): 5.768e-17  < 1e-8 : True' in o3)
check('max primal-dual gap normalized 9.895e-15 < 1e-8',
      'max primal-dual gap (normalized)  : 9.895e-15  < 1e-8 : True' in o3)
check('min (F_LP24-F_Lambda24) >=0 reported True',
      'min (F_LP24 - F_Lambda24) over 20 grid points: 0.0000449513' in o3 and 'True' in o3)
check('exact Fraction dual certificates violations=0 (two points)',
      o3.count('shells=2000 violations=0')==2)
check('exact bracket contains D(y_frac): True at both points',
      o3.count('exact bracket contains D(y_frac): True')==2)
check('mean relative gaps 0.232689 vs 0.102133',
      'mean = 0.232689' in o3 and 'mean = 0.102133' in o3)

# 3. Track 4 Faure RMT + affine p=17,19
print('\n=== TRACK 4: Faure RMT / affine p=17,19 ===')
d4=json.loads((EXP/'round34_faure_rmt.json').read_text())
sets=d4['H4A']['sets']
def stats(k):
    m=sets[k]['methods']['power']['mean_r']
    return m['mean'], m['ci95_low'], m['ci95_high'], m['n_bootstrap']
mwr,mlo,mhi,nb=stats('W_no_run_T150_band')
check('W_no_run T150 <r>=0.558580 CI [0.482143,0.638130], B=10000',
      abs(mwr-0.5585804140033424)<1e-9 and abs(mlo-0.482143)<1e-5 and abs(mhi-0.638130)<1e-5 and nb==10000,
      (mwr,mlo,mhi))
mac,alo,ahi,_=stats('W_AC_T100_band_N128')
check('W_AC T100 N128 <r>=0.535991 CI [0.496437,0.576296]',
      abs(mac-0.5359909341983681)<1e-9 and abs(alo-0.496437)<1e-5 and abs(ahi-0.576296)<1e-5,
      (mac,alo,ahi))
check('r benchmarks 0.386294,0.5307,0.5996',
      abs(d4['verdicts']['H4A_benchmark_poisson_exact']-0.3862943611198906)<1e-12 and
      d4['verdicts']['H4A_benchmark_goe_ref']==0.5307 and d4['verdicts']['H4A_benchmark_gue_ref']==0.5996)
check('W_no_run >=80 levels False; W_AC True',
      d4['verdicts']['H4A_W_no_run_at_least_80_levels'] is False and
      d4['verdicts']['H4A_W_AC_at_least_80_levels'] is True)
check('H4B p=17 gap 0.183583189175',
      abs(d4['H4B']['D']['17']['Delta_p_aff']-0.18358318917471314)<1e-12,
      d4['H4B']['D']['17'].get('Delta_p_aff'))
check('H4B p=19 gap 0.157718695748',
      abs(d4['H4B']['D']['19']['Delta_p_aff']-0.15771869574835218)<1e-12,
      d4['H4B']['D']['19'].get('Delta_p_aff'))
check('H4B all p=5..19 positive, min 0.105806 at p=5',
      d4['H4B']['all_positive'] is True and abs(d4['H4B']['min_Delta_p_aff']-0.1058061796222608)<1e-12 and d4['H4B']['min_Delta_p']==5)
nc=d4['H4B']['null_control']
check('coboundary null max|Delta|=0 and |lambda-1|<=1e-10',
      nc['max_abs_Delta_null']==0.0 and nc['max_minres_at_delta']<1e-10 and nc['pass_lt_1e_10'] is True,
      nc['max_minres_at_delta'])
o4=(EXP/'output_round34_faure_rmt.txt').read_text()
check('Track4 output reports W_no_run at least 80 levels caveat',
      'W_no_run leading band has far fewer than 80' in o4)

# 4. Track 5 2D Cavity QED
print('\n=== TRACK 5: 2D cavity QED / Kubo ===')
o5=(EXP/'output_round34_cavity_qed_2d_ldos.txt').read_text()
for s in ['PASS Hermiticity (<1e-14)      : True',
          'PASS anti-Hermitian part       : True',
          'PASS Lindblad trace (<1e-14)  : True',
          'PASS Kubo clean check (<1e-12): True',
          'PASS spectral G vs LU (<1e-12): True',
          'PASS flat null parity          : True',
          'PASS spectral sum rule (<1e-3): True']:
    check('Track5 '+s.strip(), s in o5)
check('H5A verdict MIXED and 3-aperture-specific not established',
      'H5A verdict: MIXED' in o5 and '3-aperture-specific effect vs matched single and flat-pole null NOT ESTABLISHED' in o5)
check('spatial focusing vs flat null: max |sigma|=23.894%',
      'spatial-focusing effect (3ap vs flat_3ap): max|sigma|=23.894%' in o5)
check('pole-spectrum effect flat_3ap vs flat_single: max |sigma|=0.005%',
      'pole-spectrum effect (flat_3ap vs flat_single): max|sigma|=0.005%' in o5)
check('matched-single effect max sigma 2.038% and IPR 1.869%',
      'max |shift| sigma20          =    2.038%' in o5 and 'max |shift| ipr20            =    1.869%' in o5)

# 5. Lean dual builds/axioms
print('\n=== LEAN DUAL BUILD / AXIOMS ===')
for rel in ['lean/berggren-zeta/BerggrenZeta/BrandtHeckeCommutativity.lean',
             'lean/berggren-zeta/BerggrenZeta/Gegenbauer24DTower.lean',
             'lean/prove2me-bridge/Prove2meBridge/AffineCoboundaryInvariance.lean']:
    txt=(ROOT/rel).read_text()
    bad=[pat for pat in ['sorry','admit','native_decide']
         if re.search(r'(?<![A-Za-z0-9_])'+pat+r'(?![A-Za-z0-9_])', txt)]
    check(rel+' no forbidden tokens', not bad, str(bad))
for proj in ['berggren-zeta','prove2me-bridge']:
    pdir=L/proj
    r=subprocess.run(['lake','build'],cwd=str(pdir),capture_output=True,text=True,timeout=900)
    last=(r.stdout or '').strip().splitlines()[-1] if (r.stdout or '').strip() else (r.stderr or '')[-200:]
    check(f'{proj} lake build exit0', r.returncode==0, last)
    r=subprocess.run(['lake','env','lean','scripts/check_axioms.lean'],cwd=str(pdir),
                      capture_output=True,text=True,timeout=900)
    out=(r.stdout or '')+'\n'+(r.stderr or '')
    check(f'{proj} check_axioms exit0', r.returncode==0,
          out.strip().splitlines()[-1] if out.strip() else '')
    check(f'{proj} check_axioms no sorryAx/trustCompiler',
          'sorryAx' not in out and 'trustCompiler' not in out)
    check(f'{proj} check_axioms standard axioms', 'propext' in out and 'Quot.sound' in out)
bm=list((L/'berggren-zeta'/'BerggrenZeta').glob('*.lean'))
pm=list((L/'prove2me-bridge'/'Prove2meBridge').glob('*.lean'))
check('berggren-zeta has 24 BerggrenZeta modules', len(bm)==24, len(bm))
check('prove2me-bridge has 13 Prove2meBridge modules', len(pm)==13, len(pm))

# 6. ~/lean clean
r=subprocess.run(['git','-C','/home/raver1975/lean','status','--short'],capture_output=True,text=True,timeout=60)
check('~/lean git status clean', r.returncode==0 and r.stdout.strip()=='', r.stdout.strip()[:200])

fails=[c for c in checks if not c[1]]
print('\nSUMMARY:',len(checks)-len(fails),'passed,',len(fails),'failed')
if fails: print('FAILED:',fails)
sys.exit(0 if not fails else 1)
