# Round 34 Track 2 — Genus-4 Schottky form J8 and genus-3 Miyawaki lift from root-shell Gram counts (H2A, H2B)

**Date:** 2027-01-01 (Round 34, Track 2).
**Script:** `../experiments/pythagorean_zeta_round34_genus34_schottky.py`
**Output:** `../experiments/output_round34_genus34_schottky.txt` (exit 0, 152 lines, 27.01 s script-reported; 29.70 s wall).
**Environment:** Python 3.12.3; numpy 2.5.2; numba 0.68.0; fpylll True; sympy True.
**Scope:** exact integer and `fractions.Fraction` arithmetic for every lattice count, Gram matrix, linear solve and Hecke/ratio check. Floating point is used only for the Leech basis LLL reduction and integer-coordinate shell enumeration, whose norms and inner products are rounded and asserted integral. `/home/raver1975/lean` is read-only and was never touched; all files written are under `/home/raver1975/newmath`.

## 0. Verdict in one box

1. **H2A, g ≤ 3 — exact vanishing confirmed, no bug flagged.** Over all 33 core root-shell Gram matrices (g=1: 1 matrix; g=2: all 5 with diagonal 2 and off-diagonal in `{-2,-1,0,1,2}`; g=3: all 27 with off-diagonal in `{-1,0,1}^3`) and over all 125 g=3 matrices with off-diagonal in `{-2,-1,0,1,2}^3`, `r_{E8^2}^{(g)}(T) − r_{D16+}^{(g)}(T) = 0` in **every** case (0 mismatches). Genus-1 theta series checked exactly:
   - `E8^2`: `q^1=480`, `q^2=2*2160+240^2=61920`;
   - `D16+`: `q^1=480`, `q^2=29152+32768=61920`;
   - `E4^2 = 1 + 480q + 61920q^2 + ...` — both match, and `M_8(SL2(Z))=C E4^2`.
2. **H2A, g = 4 — strictly nonzero separation at D4, establishing `J8 ≠ 0`.** On the D4 root Gram matrix `T_D4 = (1/2)*[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]]`:
   - `r_{E8^2}^{(4)}(T_D4) = 7,257,600`;
   - `r_{D16+}^{(4)}(T_D4) = 2,096,640`;
   - difference `= +5,160,960 = 2^14 * 3^2 * 5 * 7`.
3. **H2A, g = 4 — Schottky ratios match the published table exactly.** Using the Igusa normalization
   `J8 = (1/5160960)(Theta_{E8^2}^{(4)} − Theta_{D16+}^{(4)})`, the computed coefficients are `1, −1, 2, 6, −12, 40` at `D4, A4, A3+A1, A2+A2, A2+2A1, A1^4`, exactly matching the published table of Cléry–van der Geer (PAMQ 11 (2015), 21–47, §6) and the normalization `a(D4(1/2))=1`.
4. **H2B — genus-3 Niemeier root counts recover the Miyawaki table exactly.** On `E8^3, D24+, A24, D12^2, Lambda24` at `N0=[1 1 1;1 1 1]`, `[1 1 1;0 0 1]`, `I3=[1 1 1;0 0 0]`, exact rational linear algebra over the Nagaoka–Takemori decomposition recovers `(Y12,X12,F12) = (1,1,1)`, `(7674,84,18)`, `(114476,1132,164)`, matching the published Miyawaki table.
5. **H2B — the genus-1-cancelling combination decomposes exactly as**
   `F = 15 Theta_{D24+}^{(3)} − 23 Theta_{E8^3}^{(3)} + 8 Theta_{Lambda24}^{(3)} = 529920 (X12^{(3)} + 70 F12^{(3)}) = 529920 X12^{(3)} + 37094400 F12^{(3)}`.
   Its Siegel operator is `Phi(F) = 529920 Phi(X12^{(3)}) = 529920 chi12` (genus 2), matching Round 32/33 exactly, and its genus-3 cuspidal part is `37094400 F12^{(3)}`, with `S12(Sp6(Z)) = C F12` 1-dimensional (Miyawaki lift).
6. **Leech is rootless.** `r_{Lambda24}^{(3)}(T)=0` on every root-shell `T`; off the root shell we compute nonzero exact shell-2 coefficients, e.g. at `2N0`: `805,620,816,000`; at `2I3`: `790,314,020,496,000`; at `2(A2+A1)`: `45,114,765,696,000`.

## 1. Conventions and exact lattice constructions

For an even lattice `L` and a half-integral symmetric `g×g` matrix `T`,
`r_L^{(g)}(T) = #{(v1,...,vg) in L^g : (v_i·v_j) = (2T)_{ij}}`,
the coefficient of `q^T` in `Theta_L^{(g)}(Omega) = sum_{(v_i)} exp(pi i tr(Gram(v) Omega))`, where `q^T = exp(2pi i tr(T Omega))`. Thus `2T` is the Gram matrix of `(v1,...,vg)`; for roots `(v_i·v_i)=2`, so `2T` has diagonal 2 and off-diagonal entries in `{-2,-1,0,1,2}`.

All roots are stored in exact integer coordinates `w = 2v`, so the actual inner product is `(w·w')/4`; all divisions are asserted exact. Root systems constructed:
- `E8` in standard coordinates: `240` roots (`±e_i±e_j`, and `(1/2)(±1,...,±1)` with an even number of minus signs). `E8^2 = E8 ⊕ E8`: `480` roots.
- `D16+ = D16 ∪ (D16 + (1/2)^16)`: the roots are exactly the `480` `D16` roots `±e_i±e_j`; the spinor coset has minimum norm 4 (for example `(1/2)^16`), so it contributes no roots but does contribute to the `q^2` coefficient below.
- `E8^3`: `720` roots; `D24+`: `1104` roots; `A24`: `600` roots (`e_i−e_j` in 25 coordinates); `D12^2`: `528` roots; `Lambda24`: `0` roots, shell 2 has `196560` vectors (exact integer-coordinate enumeration, integer norm² = 32, divided by 8 gives norm² = 4).

Genus-1 theta check (output lines 17–22):
- `E8^2`: `q^1 = 2*240 = 480`, `q^2 = 2*2160 + 240^2 = 61920`.
- `D16+`: `q^1 = 480`; `q^2 = 29152 + 32768 = 61920`, where `29152 = 2*16 + C(16,4)*16` counts `±2e_i` and `±e_i±e_j±e_k±e_l` in `D16`, and `32768 = 2^15` counts spinor-coset vectors `(x+(1/2)^16)` with `x in {0,-1}^16` of even sum (all have norm² 4).
- `E4^2 = 1 + 480q + 61920q^2 + ...`; both theta series equal `E4^2`, as expected for rank-16 even unimodular lattices.

## 2. H2A, g = 1, 2, 3 — exact vanishing of `r_{E8^2} − r_{D16+}`

Full output is lines 24–71. The g=1 and g=2 tables are:

| g | Gram `2T` | `r_{E8^2}` | `r_{D16+}` | difference |
|---:|---|---:|---:|---:|
| 1 | `[[2]]` | 480 | 480 | 0 |
| 2 | `[[2,-2],[-2,2]]` | 480 | 480 | 0 |
| 2 | `[[2,-1],[-1,2]]` | 26,880 | 26,880 | 0 |
| 2 | `[[2,0],[0,2]]` | 175,680 | 175,680 | 0 |
| 2 | `[[2,1],[1,2]]` | 26,880 | 26,880 | 0 |
| 2 | `[[2,2],[2,2]]` | 480 | 480 | 0 |

For g=3 all 27 matrices `2T=[[2,a,b],[a,2,c],[b,c,2]]` with `(a,b,c) in {-1,0,1}^3` give identical counts for `E8^2` and `D16+` (full 27-row table in output lines 40–66). Representative rows:

| Gram `2T` | type | `r_{E8^2}^{(3)} = r_{D16+}^{(3)}` |
|---|---|---:|
| `[[2,-1,0],[-1,2,-1],[0,-1,2]]` | A3 Cartan | 725,760 |
| `[[2,1,1],[1,2,1],[1,1,2]]` | A3 / `N0` Gram | 725,760 |
| `[[2,-1,0],[-1,2,0],[0,0,2]]` | A2⊕A1 | 8,386,560 |
| `[[2,0,0],[0,2,0],[0,0,2]]` | A1^3 | 47,174,400 |
| `[[2,-1,-1],[-1,2,-1],[-1,-1,2]]` | rank-2 PSD | 26,880 |

All 27 give difference 0; the extended test over all 125 matrices with `(a,b,c) in {-2,-1,0,1,2}^3` also gives `tested=125, nonzero differences=0` (output line 68). This is consistent with the dimension facts `S_8(Sp_2(Z)) = S_8(Sp_4(Z)) = S_8(Sp_6(Z)) = {0}`: both theta series have constant term 1, so their difference is a weight-8 cusp form, hence identically zero.

## 3. H2A, g = 4 — the Schottky form `J8 = (1/5160960)(Theta_{E8^2} − Theta_{D16+})`

Exact full backtracking counts (output lines 73–87; symmetry shortcut verified against full counts on D4 and A4 with difference `(0,0)`):

| root system of `2T` | `r_{E8^2}^{(4)}` | `r_{D16+}^{(4)}` | difference | difference / 5,160,960 | published `a(T,J8)` |
|---|---:|---:|---:|---:|---:|
| D4 | 7,257,600 | 2,096,640 | 5,160,960 | 1 | 1 |
| D4 (sign-conjugate, all +1 edges) | 7,257,600 | 2,096,640 | 5,160,960 | 1 | 1 |
| A4 | 11,612,160 | 16,773,120 | −5,160,960 | −1 | −1 |
| A3⊕A1 | 203,212,800 | 192,890,880 | 10,321,920 | 2 | 2 |
| A2⊕A2 | 399,974,400 | 369,008,640 | 30,965,760 | 6 | 6 |
| A2⊕2A1 | 1,799,884,800 | 1,861,816,320 | −61,931,520 | −12 | −12 |
| A1^4 | 9,064,742,400 | 8,858,304,000 | 206,438,400 | 40 | 40 |

The normalization constant is
`5,160,960 = 2^14 · 3^2 · 5 · 7`,
matching Igusa's identity `(2^14·3^2·5·7) J8 = Theta_{E8^2}^{(4)} − Theta_{D16+}^{(4)}` and the table of Cléry–van der Geer (`D4(1/2): 1`, `A4(1/2): −1`, `A3(1/2)⊕A1(1/2): 2`, `2A2(1/2): 6`, `2A1(1/2)⊕A2(1/2): −12`; the `1_4` row `40` equals our `A1^4` value after multiplying by 5,160,960). Thus `dim S_8(Sp_8(Z)) = 1` is realized by the nonzero difference of the two rank-16 theta series, and all leading coefficients agree with the published form.

Consistency with the literature normalization: the published representation number `r(E8,D4) = 1152·3150 = 3,628,800` and a D4 root subsystem contributes `|W(D4)| = 192` ordered simple systems with the fixed D4 Cartan Gram matrix. Our counts are `7,257,600 = 2·192·18,900` for `E8^2` and `2,096,640 = 192·10,920` for `D16+`; their difference is `5,160,960 = 192·26,880`, confirming the sign and magnitude.

## 4. H2B — genus-3 Niemeier root counts, `S12(Sp6(Z)) = C F12` and the Leech lattice

### 4.1 Exact root-shell counts

All matrices have `2T` diagonal 2 (i.e. roots). `Lambda24` is rootless, so its column is exactly 0 for every root-type `T`.

| lattice | roots | `N0 = [[2,1,1],[1,2,1],[1,1,2]]` | `A2+A1 = [[2,1,0],[1,2,0],[0,0,2]]` | `I3 = [[2,0,0],[0,2,0],[0,0,2]]` |
|---|---:|---:|---:|---:|
| E8^3 | 720 | 1,088,640 | 22,256,640 | 219,024,000 |
| D24+ | 1104 | 4,177,536 | 81,607,680 | 781,393,536 |
| A24 | 600 | 607,200 | 12,751,200 | 127,512,000 |
| D12^2 | 528 | 401,280 | 8,616,960 | 87,322,752 |
| Lambda24 | 0 | 0 | 0 | 0 |

The A3 Cartan sign-conjugate Gram `[[2,-1,0],[-1,2,-1],[0,-1,2]]` gives the same counts as `N0` for all four rootful lattices (`E8^3: 1,088,640`; `D24+: 4,177,536`; `A24: 607,200`; `D12^2: 401,280`). This reproduces Nagaoka–Takemori's Table 7 values for `D24+` (`4,177,536; 81,607,680; 781,393,536`) exactly.

### 4.2 Exact recovery of the Nagaoka–Takemori / Miyawaki decomposition

Nagaoka–Takemori (arXiv:1504.06715, Theorem 6 and Remark 1) write, for a Niemeier lattice with Coxeter number `h`,
`Theta_L^{(3)} = E4^{(3)3} + c0(h) Y12^{(3)} + c1(h) X12^{(3)} + c2(h) F12^{(3)}`,
with
`c0(h)=24h−720`, `c1(h)=48(h−30)^2`, `c2(h)=24(h−30)(2h^2+48h+1571)`.
Coxeter numbers used: `E8^3: h=30`, `D24+: h=46`, `A24: h=25`, `D12^2: h=22`, `Lambda24: h=0`.

At each `T`, using `E8^3` (whose theta is `E4^{(3)3}`) and solving the exact 3×3 linear system over `Fraction` using `D24+, A24, D12^2` gives:

| `T` | recovered `(Y12, X12, F12)` | published `(Y12, X12, F12)` |
|---|---|---|
| `N0 [1 1 1;1 1 1]` | `(1, 1, 1)` | `(1, 1, 1)` |
| `A2+A1 [1 1 1;0 0 1]` | `(7674, 84, 18)` | `(7674, 84, 18)` |
| `I3 [1 1 1;0 0 0]` | `(114476, 1132, 164)` | `(114476, 1132, 164)` |

Exact match (`Exact match with published (Y12,X12,F12): True`). In particular `F12` has the Miyawaki normalization `F12(N0)=1`, `F12(A2+A1)=18`, `F12(I3)=164`, and `S12(Sp6(Z)) = C F12` is 1-dimensional (Miyawaki lift of `Delta` with respect to the Duke–Imamoglu lift of `phi20`; Ikeda's theorem).

### 4.3 The genus-1-cancelling combination

For `F = 15 Theta_{D24+}^{(3)} − 23 Theta_{E8^3}^{(3)} + 8 Theta_{Lambda24}^{(3)}`:
- genus-1 theta: `15(E4^3 + 384 Delta) − 23 E4^3 + 8(E4^3 − 720 Delta) = 0`;
- substituting the decomposition:
  `15(c0,c1,c2)_{h=46} + 8(c0,c1,c2)_{h=0} = (0, 529920, 37094400)`;
- hence
  `F = 529920 X12^{(3)} + 37094400 F12^{(3)} = 529920 (X12^{(3)} + 70 F12^{(3)})`.

Exact values:

| `T` | `F(T)` | `F(T)/529920` | `X12(T)+70 F12(T)` |
|---|---:|---:|---:|
| `N0` | 37,624,320 | 71 | 71 |
| `A2+A1` | 712,212,480 | 1344 | 1344 |
| `I3` | 6,683,351,040 | 12612 | 12612 |

Since `Phi(X12^{(3)}) = X12^{(2)} = chi12` and `Phi(F12^{(3)})=0`, `Phi(F) = 529920 chi12`, exactly the genus-2 combination `F = 15 Theta_{D24+}^{(2)} − 23 Theta_{E8^3}^{(2)} + 8 Theta_{Lambda24}^{(2)} = 529920 chi12` of Round 32/33. The genus-3 cuspidal part is `37094400 F12^{(3)}`, i.e. `529920*70` times the unique normalized Miyawaki form.

### 4.4 Nonzero Leech coefficients off the root shell

On the Leech lattice root-shell coefficients are zero; to verify that the Leech lattice still contributes at genus 3 we computed exact shell-2 coefficients. The shell-2 integer enumeration gives `196560` vectors of norm² 32 (norm² 4 in standard normalization) and inner-product histogram `{-4:1, -2:4600, -1:47104, 0:93150, 1:47104, 2:4600, 4:1}`. Using the classical fact that `Co0` is transitive on ordered pairs of shell-2 vectors with fixed inner product (and verifying constancy on 8 random `v2` per class for three choices of `v1`; 0 mismatches):

| Gram `2T` | shell-2 class size | `N(v3)` per `v2` | `r_{Lambda24}^{(3)}(T)` |
|---|---:|---:|---:|
| `2N0 = [[4,2,2],[2,4,2],[2,2,4]]` | 4600 | 891 | 805,620,816,000 |
| `2I3 = [[4,0,0],[0,4,0],[0,0,4]]` | 93150 | 43164 | 790,314,020,496,000 |
| `2(A2+A1) = [[4,2,0],[2,4,0],[0,0,4]]` | 4600 | 49896 | 45,114,765,696,000 |

These Leech shell-2 values are not cross-checked against an independent published table here; they are direct exact lattice counts, with the pair-transitivity input classical and numerically spot-checked.

## 5. Corrections, errata and caveats

1. **Genus-1-cancelling does not mean genus-3 cuspidal.** The combination `F = 15 Theta_{D24+} − 23 Theta_{E8^3} + 8 Theta_{Lambda24}` has zero genus-1 theta but its genus-3 Siegel operator is nonzero: `Phi(F) = 529920 chi12` (genus 2). Thus `F` is **not** an element of `S12(Sp6(Z)) = C F12`; it is `529920 X12^{(3)} + 37094400 F12^{(3)}`. The cuspidal part is `37094400 F12^{(3)}`. This is a correction to the natural reading of H2B as "the combination lands in S12(Sp6)".
2. **Nagaoka–Takemori Theorem 6 formula erratum (web rendering).** The HTML rendering of arXiv:1504.06715 Theorem 6 displays `c1 = 48h^2 − 2800h + 43200`, whereas Remark 1 and Table 1 of the same paper give `c1 = 48(h−30)^2 = 48h^2 − 2880h + 43200`. Our exact linear solve reproduces the published `(Y12,X12,F12)` values only with the `2880` coefficient (we used `48(h−30)^2`), confirming Remark 1/Table 1.
3. **Leech root-shell coefficients vanish exactly** because `Lambda24` has minimum norm 4. Any genus-3 coefficient with a root-type `T` (diagonal 1) gets 0 from Leech; nonzero Leech contributions require diagonal 2 (shell-2 Gram entries), where we computed the three values above.
4. **Symmetry reduction at g=4.** Full backtracking and fixed-first-root-times-480 counts were compared at D4 and A4 and agreed with `(0,0)` discrepancies. The transitivity input is exact for these lattices: `Aut(E8^2)` contains `W(E8)^2 ⋊ S2`, and `Aut(D16+)` contains `W(D16)`; both are transitive on roots.
5. **Leech transitivity.** `Co0` transitivity on ordered pairs of minimal vectors with fixed inner product is classical (Conway–Sloane SPLAG; also Theorem II.2.2 of Alossaimi's thesis). The script additionally spot-checks constancy over random `v2` samples and three choices of `v1` (0 mismatches).
6. **Convention note.** In this report `2T` is the Gram matrix of the vectors, matching the Round 32/33 convention and the `Sym_g^*(Z)` Fourier convention of Nagaoka–Takemori (`q^T = exp(2pi i tr(TZ))`). For `T_D4` the matrix has diagonal 1 and off-diagonal `-1/2`; the Gram matrix `2T_D4` is the D4 Cartan matrix with determinant 4.

## 6. Proved/exact vs. numerical

**Exact / symbolic.**
- All root systems are explicit integer coordinates; all inner products are exact integer division by 4.
- All `E8^2` and `D16+` genus 1–4 coefficients are exact integer bitmask counts; all genus-1, genus-2 and genus-3 vanishing checks are exact.
- All Niemeier genus-3 root-shell counts (`E8^3, D24+, A24, D12^2`) are exact integer bitmask counts.
- The linear solve for `(Y12,X12,F12)` uses `fractions.Fraction`; all documented table matches are exact.
- The Leech shell-2 Gram counts are exact integer arithmetic *given* the shell-2 vector list; the shell list itself is generated by floating-point LLL and enumerated with tolerance `1e-4` on norm²=32, then asserted to integer norms and exact dot products.

**Numerical only.** LLL reduction of the 24×24 Leech basis (fpylll) and the floating-point shell-2 enumeration (as in Round 33, verified `196560` vectors and exact norm² 32). The Co0 pair-transitivity assertions are classical theorem inputs, with random sampling checks.

## 7. Literature and novelty notes

- Igusa's identity `(2^14·3^2·5·7) J8 = Theta_{E8 ⊕ E8} − Theta_{D16+}` and the Schottky form `J8 ∈ S_8(Sp_8(Z))`: classical (Igusa; Poor, Proc. AMS 124 (1996), 2079–2085; Poor–Yuen).
- Published Schottky Fourier coefficient table `{D4:1, A4:-1, A3⊕A1:2, 2A2:6, 2A1⊕A2:-12, 1_4:40}`: Cléry–van der Geer, "Constructing vector-valued Siegel modular forms from scalar-valued Siegel modular forms", PAMQ 11 (2015), 21–47, §6. Our direct lattice counts reproduce all six ratios exactly.
- Niemeier genus-3 theta series decomposition `Theta_L^(3) = E4^3 + c0 Y12 + c1 X12 + c2 F12` and the Miyawaki table: Nagaoka–Takemori, "Notes on theta series for Niemeier lattices", arXiv:1504.06715 (Theorem 6, Remark 1, Table 1); Miyawaki, Kyushu J. Math. 46 (1992), 307–339 (`dim S12(Sp6(Z)) = 1`, `F12(N0)=1`, `F12(A2+A1)=18`, `F12(I3)=164`); Ikeda on the Miyawaki lift.
- No new modular form, L-function or theorem is claimed. The contribution is an independent, exact lattice-enumeration verification of the weight-8 genus-4 Schottky coefficients and the weight-12 genus-3 Niemeier/Miyawaki decomposition, with explicit nonzero Leech shell-2 values.

## 8. Output map and reproduce

Output line map (`experiments/output_round34_genus34_schottky.txt`, 152 lines):
- lines 1–9: header, conventions, read-only note;
- lines 14–22: lattice root systems, exact genus-1 theta check;
- lines 24–27: g=1 vanishing table;
- lines 29–36: g=2 vanishing table (5 matrices);
- lines 38–71: g=3 vanishing table (27 matrices), extended 125-matrix check, dimension facts;
- lines 73–87: g=4 Schottky table (D4, D4 sign-conjugate, A4, A3+A1, A2+A2, A2+2A1, A1^4), ratios and normalization;
- lines 92–100: H2B root-shell counts across `E8^3, D24+, A24, D12^2, Lambda24`;
- lines 102–111: exact `(Y12,X12,F12)` recovery and published Miyawaki table match;
- lines 113–124: combination `F = 529920(X12+70 F12)`, values and Siegel-operator statement;
- lines 126–137: Leech shell-2 enumeration and exact genus-3 coefficients;
- lines 140–152: verdicts, falsification checks and runtime.

Reproduce:
```bash
cd ~/newmath
python3 experiments/pythagorean_zeta_round34_genus34_schottky.py \
  > experiments/output_round34_genus34_schottky.txt
```
The recorded run exited 0 in 27.01 s script-reported time with 152 output lines.
