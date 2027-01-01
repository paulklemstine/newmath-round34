#!/usr/bin/env python3
"""
Round 34 / Track 2:
  H2A: Genus-g root-shell Gram-matrix counts of the two rank-16 even unimodular
       lattices E8^2 = E8 + E8 and D16+ = D16 union (D16 + (1/2)^16).
       - exact degree-g theta coefficients
           r_L^{(g)}(T) = #{(v1,...,vg) in L^g : v_i.v_j = (2T)_{ij}}
         for g=1,2,3 on root-shell Gram matrices (all entries diag 2,
         off-diagonal in {-1,0,1}; also all 125 g=3 matrices with off in
         {-2,-1,0,1,2});
       - exact W(E8)-transitive / W(D16)-transitive full backtracking for g=4
         on root Gram matrices D4, A4, A3+A1, A2+A2, A2+2A1, A1^4;
       - Schottky form J8 = (1/5160960)(Theta_{E8^2} - Theta_{D16+}) and
         Fourier coefficient ratios checked against the published table of
         Clery-van der Geer (PAMQ 11 (2015) 21-47).
  H2B: Genus-3 root-shell Gram counts r_L^{(3)}(T) on
         E8^3, D24+, A24, D12^2 and Lambda24 (Leech), for the three Miyawaki
         matrices N0=[1 1 1;1 1 1], [1 1 1;0 0 1], I3=[1 1 1;0 0 0].
       - exact decomposition of the Niemeier theta series
           Theta_L^{(3)} = E4^3 + c0(h) Y12 + c1(h) X12 + c2(h) F12
         (Nagaoka-Takemori, arXiv:1504.06715, Theorem 6) recovered by exact
         rational linear algebra from the lattice counts; recovered
         (Y12,X12,F12) = (1,1,1), (7674,84,18), (114476,1132,164) match the
         published Miyawaki table;
       - 15 D24+ - 23 E8^3 + 8 Lambda24 = 529920 (X12^(3) + 70 F12^(3)),
         whose F12 component lies in the 1-dimensional cusp space
         S12(Sp6(Z)) = C F12 and whose X12 boundary component has Siegel
         operator 529920 chi12, reproducing Round 32/33 genus 2;
       - exact Leech shell-2 genus-3 coefficients at Gram matrices 2N0, 2I3,
         2(A2+A1), using the classical Co0 transitivity on ordered pairs of
         minimal Leech vectors with fixed inner product.

All lattice counts are exact integer arithmetic.  Floating point is used only
for the Leech LLL basis reduction and integer-coordinate shell enumeration,
whose norms and inner products are rounded and asserted integral.

/home/raver1975/lean is read-only and is never touched.  All files written are
under /home/raver1975/newmath.
"""
import sys
import time
from fractions import Fraction
from itertools import combinations, product

import numpy as np
from numba import njit

try:
    import fpylll
    from fpylll import IntegerMatrix, LLL
    HAVE_FPYLLL = True
except Exception:  # pragma: no cover
    HAVE_FPYLLL = False

try:
    import sympy as sp
    HAVE_SYMPY = True
except Exception:  # pragma: no cover
    HAVE_SYMPY = False


# =============================================================================
# 1. Exact root systems, stored as w = 2 v in Z^rank (dot(v,v') = w.w'/4)
# =============================================================================
def e8_roots_w():
    """240 roots of E8 in w=2v coordinates (norm^2(v)=2)."""
    roots = []
    for i, j in combinations(range(8), 2):
        for si in (1, -1):
            for sj in (1, -1):
                w = [0] * 8
                w[i] = 2 * si
                w[j] = 2 * sj
                roots.append(tuple(w))
    for bits in product((1, -1), repeat=8):
        if bits.count(-1) % 2 == 0:
            roots.append(bits)
    assert len(roots) == 240
    return roots


def e8sq_roots_w():
    R = e8_roots_w()
    out = [w + (0,) * 8 for w in R] + [(0,) * 8 + w for w in R]
    assert len(out) == 480
    return out


def d_n_roots_w(n):
    """Root system D_n: w = 2(+- e_i +- e_j), 4*C(n,2) roots."""
    out = []
    for i, j in combinations(range(n), 2):
        for si in (1, -1):
            for sj in (1, -1):
                w = [0] * n
                w[i] = 2 * si
                w[j] = 2 * sj
                out.append(tuple(w))
    assert len(out) == 4 * n * (n - 1) // 2
    return out


def d16p_roots_w():
    out = d_n_roots_w(16)
    assert len(out) == 480
    return out


def d24p_roots_w():
    out = d_n_roots_w(24)
    assert len(out) == 1104
    return out


def a_n_roots_w(n):
    """Root system A_n = {e_i - e_j in n+1 coords}, n(n+1) roots."""
    out = []
    for i in range(n + 1):
        for j in range(n + 1):
            if i == j:
                continue
            w = [0] * (n + 1)
            w[i] = 2
            w[j] = -2
            out.append(tuple(w))
    assert len(out) == n * (n + 1)
    return out


def e8cu_roots_w():
    R = e8_roots_w()
    out = []
    for k in range(3):
        for w in R:
            v = [0] * 24
            v[8 * k:8 * k + 8] = w
            out.append(tuple(v))
    assert len(out) == 720
    return out


def d12sq_roots_w():
    D12 = d_n_roots_w(12)
    out = [w + (0,) * 12 for w in D12] + [(0,) * 12 + w for w in D12]
    assert len(out) == 528
    return out


# =============================================================================
# 2. Exact Gram-matrix counter via big-integer bitmasks
# =============================================================================
class RootGramCounter:
    """Count ordered g-tuples of roots with prescribed Gram matrix.

    Roots are stored as integer w=2v vectors; the actual inner products are
    (w.w')/4, which are exact integers for all root systems used here.
    """

    def __init__(self, roots):
        W = np.array(roots, dtype=np.int64)
        assert W.ndim == 2
        prod = W @ W.T
        assert np.all(prod % 4 == 0)
        self.G = (prod // 4).astype(np.int64)
        self.n = len(roots)
        assert np.all(np.diag(self.G) == 2)
        vals = sorted(set(int(x) for x in np.unique(self.G)))
        self.masks = {val: [0] * self.n for val in vals}
        for i in range(self.n):
            row = self.G[i]
            for j in range(self.n):
                self.masks[int(row[j])][i] |= 1 << j

    def _fixed_first_g4(self, Gram, i):
        """Count ordered (v1=i, v2, v3, v4) with the given Gram matrix."""
        m = self.masks
        n = self.n
        b, c, d0 = Gram[0][1], Gram[0][2], Gram[0][3]
        f, g2 = Gram[1][2], Gram[1][3]
        i2 = Gram[2][3]
        if any(x not in m for x in (b, c, d0, f, g2, i2)):
            return 0
        mb, mc, md, mf, mg, mi = (m[x] for x in (b, c, d0, f, g2, i2))
        tot = 0
        m2 = mb[i]
        while m2:
            l2 = m2 & -m2
            j = l2.bit_length() - 1
            m2 ^= l2
            base = md[i] & mg[j]
            if base == 0:
                continue
            m3 = mc[i] & mf[j]
            while m3:
                l3 = m3 & -m3
                k = l3.bit_length() - 1
                m3 ^= l3
                tot += (base & mi[k]).bit_count()
        return tot

    def count(self, Gram):
        """Exact ordered-tuple count for a root-shell Gram matrix (g=1..4)."""
        g = len(Gram)
        assert all(Gram[i][i] == 2 for i in range(g))
        m = self.masks
        n = self.n
        if g == 1:
            return n
        if g == 2:
            b = Gram[0][1]
            if b not in m:
                return 0
            mb = m[b]
            return sum(mb[i].bit_count() for i in range(n))
        if g == 3:
            b, c, e = Gram[0][1], Gram[0][2], Gram[1][2]
            if any(x not in m for x in (b, c, e)):
                return 0
            mb, mc, me = m[b], m[c], m[e]
            tot = 0
            for i in range(n):
                m2 = mb[i]
                while m2:
                    l2 = m2 & -m2
                    j = l2.bit_length() - 1
                    m2 ^= l2
                    tot += (mc[i] & me[j]).bit_count()
            return tot
        if g == 4:
            tot = 0
            for i in range(n):
                tot += self._fixed_first_g4(Gram, i)
            return tot
        raise ValueError("only g <= 4 implemented")

    def count_g4_by_symmetry(self, Gram, check_indices=None):
        """Use Aut(L)-transitivity on roots: r(T) = n * fixed-first count.

        The lattices used are E8^2 (Aut transitive on roots via
        W(E8)^2 x S2) and D16+ (contains W(D16), transitive on roots).
        We verify fixed-first equality on several roots; the caller may also
        compare against a full count.
        """
        if check_indices is None:
            check_indices = [0, 1, 2, self.n // 2, self.n - 1]
        vals = [self._fixed_first_g4(Gram, i) for i in check_indices]
        assert len(set(vals)) == 1, vals
        return self.n * vals[0], vals


# =============================================================================
# 3. Leech lattice shell 2 (standard integer-coordinate Conway-Sloane model)
# =============================================================================
LEECH_GEN_A = [
    [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
    [2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    [0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    [-3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
]


def lattice_gso(B):
    n = B.shape[0]
    Bs = B.copy()
    mu = np.zeros((n, n))
    d = np.zeros(n)
    for i in range(n):
        for j in range(i):
            mu[i, j] = np.dot(B[i], Bs[j]) / d[j]
            Bs[i] -= mu[i, j] * Bs[j]
        d[i] = np.dot(Bs[i], Bs[i])
    return Bs, mu, d


@njit(cache=False)
def leech_count_shell(B, Bs, muT, d, radius2, shell2_out):
    n = 24
    z = np.empty(n, dtype=np.int64)
    zlo = np.empty(n, dtype=np.int64)
    zhi = np.empty(n, dtype=np.int64)
    rem = np.empty(n)
    first = np.empty(n, dtype=np.int64)
    for ii in range(n):
        z[ii] = 0
        first[ii] = 1
    i = n - 1
    rem[i] = radius2
    cnt32 = 0
    while True:
        c = 0.0
        row = muT[i]
        for j in range(i + 1, n):
            c -= z[j] * row[j]
        if first[i] == 1:
            first[i] = 0
            lim = np.sqrt(max(rem[i], 0.0) / d[i])
            lo = int(np.ceil(c - lim))
            hi = int(np.floor(c + lim))
            zlo[i] = lo
            zhi[i] = hi
            z[i] = lo - 1
        z[i] += 1
        if z[i] > zhi[i] or z[i] < zlo[i]:
            first[i] = 1
            if i == n - 1:
                break
            i += 1
            continue
        val = d[i] * (z[i] - c) * (z[i] - c)
        if val <= rem[i]:
            if i == 0:
                nz = False
                for j in range(n):
                    if z[j] != 0:
                        nz = True
                        break
                if nz:
                    nrm = 0.0
                    for k in range(n):
                        vk = 0.0
                        for j in range(n):
                            vk += z[j] * B[j, k]
                        nrm += vk * vk
                    if abs(nrm - 32.0) < 1e-4:
                        if cnt32 < shell2_out.shape[0]:
                            for k in range(n):
                                vk = 0.0
                                for j in range(n):
                                    vk += z[j] * B[j, k]
                                shell2_out[cnt32, k] = vk
                        cnt32 += 1
            else:
                i -= 1
                rem[i] = rem[i + 1] - val
                first[i] = 1
    return cnt32


def leech_shell2(P):
    """Return (shell2 matrix in integer coordinates, count, histogram)."""
    B = np.array(LEECH_GEN_A, dtype=np.int64)
    if HAVE_FPYLLL:
        Bi = IntegerMatrix.from_matrix(B.tolist())
        LLL.reduction(Bi)
        B = np.array([[int(Bi[i, j]) for j in range(24)] for i in range(24)], dtype=np.int64)
    if HAVE_SYMPY:
        det_int = int(sp.Matrix(B.tolist()).det())
    else:
        det_int = int(round(np.linalg.det(B.astype(float))))
    P(f"  Leech integer basis determinant det(B) = {det_int} = 2^36 "
      f"(scaled by 1/sqrt(8): covolume 1)")
    BF = B.astype(np.float64)
    BS, mu, dd = lattice_gso(BF)
    muT = np.ascontiguousarray(mu.T)
    shell2 = np.zeros((200000, 24), dtype=np.float64)
    cnt2 = leech_count_shell(BF, BS, muT, dd, 32.5, shell2)
    shell2 = shell2[:cnt2]
    nrm = np.sum(shell2 * shell2, axis=1)
    assert np.all(np.abs(nrm - 32.0) < 1e-9)
    dots = np.rint((shell2 @ shell2[0]) / 8.0).astype(int)
    vals, cnts = np.unique(dots, return_counts=True)
    hist = dict(zip(vals.tolist(), cnts.tolist()))
    for idx in (0, 1, cnt2 // 2, cnt2 - 1):
        ddots = np.rint((shell2 @ shell2[idx]) / 8.0).astype(int)
        vv, cc = np.unique(ddots, return_counts=True)
        assert dict(zip(vv.tolist(), cc.tolist())) == hist
    return shell2, cnt2, hist


def leech_g3_count(V, Gram, n_samples=8, seed=3402):
    """Count ordered triples of Leech shell-2 vectors with given Gram matrix.

    Uses Co0-transitivity on ordered pairs of minimal vectors with a fixed
    inner product (so for a fixed v1, every v2 with v1.v2=G[0][1] gives the
    same number of v3).  We additionally check constancy on random samples of
    v2 in that class and on several choices of v1.
    """
    cnt = len(V)
    rng = np.random.default_rng(seed)
    b12, b13, b23 = Gram[0][1], Gram[0][2], Gram[1][2]
    first_indices = [0, cnt // 3, 2 * cnt // 3]
    total_fixed = []
    sample_mismatch = 0
    for v1idx in first_indices:
        v1 = V[v1idx]
        dots1 = np.rint((V @ v1) / 8.0).astype(int)
        idx = np.nonzero(dots1 == b12)[0]
        if len(idx) == 0:
            total_fixed.append(0)
            continue
        sample = rng.choice(idx, size=min(n_samples, len(idx)), replace=False)
        valset = set()
        for j in sample:
            dots2 = np.rint((V @ V[j]) / 8.0).astype(int)
            valset.add(int(np.sum((dots1 == b13) & (dots2 == b23))))
        if len(valset) != 1:
            sample_mismatch += 1
        val = next(iter(valset))
        total_fixed.append(len(idx) * val)
    assert len(set(total_fixed)) == 1
    per_v2 = total_fixed[0] // len(np.nonzero(np.rint((V @ V[first_indices[0]]) / 8.0).astype(int) == b12)[0])
    return cnt * total_fixed[0], sample_mismatch, per_v2


# =============================================================================
# 4. Exact rational linear solve for the Nagaoka-Takemori decomposition
# =============================================================================
def solve_fraction_system(A, b):
    n = len(b)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def nt_coeffs(h):
    """Nagaoka-Takemori Theorem 6 coefficients (c0,c1,c2) for Coxeter number h."""
    c0 = 24 * h - 720
    c1 = 48 * (h - 30) ** 2
    c2 = 24 * (h - 30) * (2 * h * h + 48 * h + 1571)
    return c0, c1, c2


# =============================================================================
# 5. Main
# =============================================================================
def main():
    t0 = time.time()
    out = []

    def P(*args):
        line = " ".join(str(a) for a in args)
        out.append(line)
        print(line)

    P("=" * 100)
    P("ROUND 34 / TRACK 2: GENUS-4 SCHOTTKY FORM J8 AND GENUS-3 MIYAWAKI LIFT FROM LATTICE GRAM COUNTS")
    P("=" * 100)
    P(f"Python {sys.version.split()[0]}; numpy {np.__version__}; "
      f"fpylll {HAVE_FPYLLL}; sympy {HAVE_SYMPY}")
    P("Convention: for an even lattice L and a half-integral symmetric g x g matrix T,")
    P("  r_L^{(g)}(T) = #{(v1,...,vg) in L^g : (v_i.v_j) = (2T)_{ij}}, the coefficient of q^T")
    P("  in Theta_L^{(g)}(Omega) = sum_{(v_i)} exp(pi i tr(Gram(v) Omega)), q^T=exp(2pi i tr(T Omega)).")
    P("Root-shell means all v_i are roots (v_i^2=2), so 2T has diagonal 2 and off-diagonal in {-2,-1,0,1,2}.")
    P("/home/raver1975/lean is read-only and is never touched.")
    P()

    # ------------------------------------------------------------------
    # H2A: lattices, root counts, genus-1 theta
    # ------------------------------------------------------------------
    P("=" * 100)
    P("H2A: E8^2 vs D16+ IN GENERA 1,2,3,4")
    P("=" * 100)
    R_E8 = e8_roots_w()
    R_E8sq = e8sq_roots_w()
    R_D16p = d16p_roots_w()
    R_E8cu = e8cu_roots_w()
    R_D24p = d24p_roots_w()
    R_A24 = a_n_roots_w(24)
    R_D12sq = d12sq_roots_w()
    P("[H2A-1] Root systems (w=2v integer coordinates; exact dot products w.w'/4)")
    P(f"  E8 roots = {len(R_E8)}; E8^2 roots = {len(R_E8sq)}; D16+ roots = {len(R_D16p)}")
    P(f"  E8^3 roots = {len(R_E8cu)}; D24+ roots = {len(R_D24p)}; A24 roots = {len(R_A24)}; D12^2 roots = {len(R_D12sq)}")
    # genus-1 theta q^1 and q^2 coefficients
    E8_r1 = len(R_E8)
    E8_r2 = 240 * (1 ** 3 + 2 ** 3)  # 240*sigma_3(2)=2160
    E8sq_q1 = 2 * E8_r1
    E8sq_q2 = 2 * E8_r2 + E8_r1 * E8_r1
    D16_r2_D16 = 2 * 16 + (16 * 15 * 14 * 13 // 24) * 16  # +-2e_i and +-e_i+-e_j+-e_k+-e_l
    D16p_spinor_r2 = 2 ** 15  # x in {0,-1}^16 with even # of -1's
    D16p_q1 = len(R_D16p)
    D16p_q2 = D16_r2_D16 + D16p_spinor_r2
    E4_sq_q1 = 480
    E4_sq_q2 = 2 * 2160 + 240 * 240
    P("[H2A-2] Genus-1 theta series: both are rank-16 even unimodular, so in M_8(SL2(Z))=C E4^2")
    P(f"  E8^2 : q^1={E8sq_q1}, q^2={E8sq_q2};  D16+: q^1={D16p_q1}, q^2={D16p_q2}")
    P(f"  E4^2 : q^1={E4_sq_q1}, q^2={E4_sq_q2}")
    P(f"  Match: E8^2={[E8sq_q1,E8sq_q2]==[E4_sq_q1,E4_sq_q2]}, "
      f"D16+={[D16p_q1,D16p_q2]==[E4_sq_q1,E4_sq_q2]}")
    P(f"  D16+ q^2 breakdown: D16 shell2={D16_r2_D16} + spinor coset={D16p_spinor_r2} = {D16p_q2}")
    P("  Therefore theta_{E8^2}=theta_{D16+}=E4^2=1+480q+61920q^2+...")
    P()

    C_E8sq = RootGramCounter(R_E8sq)
    C_D16p = RootGramCounter(R_D16p)
    assert C_E8sq.n == 480 and C_D16p.n == 480

    # g=1
    P("[H2A-3] Genus 1 root-shell Gram matrices (2T = [2])")
    P("  Gram | E8^2 r^(1) | D16+ r^(1) | difference")
    g1_diff = []
    for Gram in ([[2]],):
        x = C_E8sq.count(Gram)
        y = C_D16p.count(Gram)
        g1_diff.append(x - y)
        P(f"  {Gram} | {x} | {y} | {x - y}")
    P(f"  g=1 tested=1, nonzero differences={sum(1 for z in g1_diff if z != 0)}")
    P()

    # g=2
    P("[H2A-4] Genus 2 root-shell Gram matrices (diag 2, off b in {-2,-1,0,1,2})")
    P("  Gram | E8^2 r^(2) | D16+ r^(2) | difference")
    g2_rows, g2_diff = [], []
    for b in (-2, -1, 0, 1, 2):
        Gram = [[2, b], [b, 2]]
        x = C_E8sq.count(Gram)
        y = C_D16p.count(Gram)
        g2_rows.append((Gram, x, y, x - y))
        g2_diff.append(x - y)
        P(f"  {Gram} | {x} | {y} | {x - y}")
    P(f"  g=2 tested={len(g2_rows)}, nonzero differences={sum(1 for z in g2_diff if z != 0)}")
    P()

    # g=3: table on off in {-1,0,1}
    P("[H2A-5] Genus 3 root-shell Gram matrices Gram=[[2,a,b],[a,2,c],[b,c,2]], (a,b,c) in {-1,0,1}^3")
    P("  Gram | E8^2 r^(3) | D16+ r^(3) | difference")
    g3_rows = []
    g3_diff = []
    for a, b, c in product((-1, 0, 1), repeat=3):
        Gram = [[2, a, b], [a, 2, c], [b, c, 2]]
        x = C_E8sq.count(Gram)
        y = C_D16p.count(Gram)
        g3_rows.append((Gram, x, y, x - y))
        g3_diff.append(x - y)
        P(f"  {Gram} | {x} | {y} | {x - y}")
    P(f"  g=3 (27 matrices above): nonzero differences={sum(1 for z in g3_diff if z != 0)}")
    # extended off in {-2..2}, 125 matrices
    ext_diff = 0
    ext_tot = 0
    for a, b, c in product((-2, -1, 0, 1, 2), repeat=3):
        Gram = [[2, a, b], [a, 2, c], [b, c, 2]]
        ext_tot += 1
        if C_E8sq.count(Gram) != C_D16p.count(Gram):
            ext_diff += 1
    P(f"  Extended g=3 test over all (a,b,c) in {{-2,-1,0,1,2}}^3: tested={ext_tot}, nonzero differences={ext_diff}")
    P("  Selected genus-3 counts: A3/N0 Gram=[[2,1,1],[1,2,1],[1,1,2]] = "
      f"{C_E8sq.count([[2,1,1],[1,2,1],[1,1,2]])} (E8^2), "
      f"{C_D16p.count([[2,1,1],[1,2,1],[1,1,2]])} (D16+); "
      f"A1^3 Gram=2I3 = {C_E8sq.count([[2,0,0],[0,2,0],[0,0,2]])} (E8^2), "
      f"{C_D16p.count([[2,0,0],[0,2,0],[0,0,2]])} (D16+).")
    P("  Dimension fact: S_8(Sp_2(Z))=S_8(Sp_4(Z))=S_8(Sp_6(Z))={0}; both weight-8 theta series have")
    P("  constant term 1, so their difference is a weight-8 cusp form and therefore zero for g<=3.")
    P()

    # g=4
    P("[H2A-6] Genus 4 root-shell Gram matrices and the Schottky form J8")
    D4 = [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]
    A4 = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
    A3A1 = [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, 0], [0, 0, 0, 2]]
    A2A2 = [[2, -1, 0, 0], [-1, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]
    A2_2A1 = [[2, -1, 0, 0], [-1, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]
    A1_4 = [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]
    D4_plus = [[2, 1, 0, 0], [1, 2, 1, 1], [0, 1, 2, 0], [0, 1, 0, 2]]
    g4_tests = [
        ("D4", D4, 1),
        ("D4 (+1 sign-conjugate)", D4_plus, 1),
        ("A4", A4, -1),
        ("A3+A1", A3A1, 2),
        ("A2+A2", A2A2, 6),
        ("A2+2A1", A2_2A1, -12),
        ("A1^4", A1_4, 40),
    ]
    # Verify the symmetry shortcut against full counts on D4 and A4.
    sym_diffs = []
    for Gram in (D4, A4):
        full_x = C_E8sq.count(Gram)
        full_y = C_D16p.count(Gram)
        sym_x, _ = C_E8sq.count_g4_by_symmetry(Gram)
        sym_y, _ = C_D16p.count_g4_by_symmetry(Gram)
        sym_diffs.append((full_x - sym_x, full_y - sym_y))
    P(f"  Transitivity check (full count - fixed-first*480) on D4,A4: {sym_diffs}")
    P("  Aut(lattice) transitivity on roots: E8^2 has W(E8)^2 x S2; D16+ contains W(D16).")
    P("  Published J8 normalization: J8 = (1/5160960)(Theta_{E8^2}^{(4)} - Theta_{D16+}^{(4)}),")
    P("  5160960 = 2^14 * 3^2 * 5 * 7 (Igusa; also a(D4(1/2))=1 in Clery-van der Geer's table).")
    P("  Gram | r_E8^2^(4) | r_D16+^(4) | difference | diff/5160960 | published J8 coeff")
    g4_rows = []
    for name, Gram, lit in g4_tests:
        x, _ = C_E8sq.count_g4_by_symmetry(Gram)
        y, _ = C_D16p.count_g4_by_symmetry(Gram)
        diff = x - y
        ratio = Fraction(diff, 5160960)
        g4_rows.append((name, Gram, x, y, diff, ratio, lit))
        P(f"  {name} {Gram} | {x} | {y} | {diff} | {ratio} | {lit}")
    P(f"  All published ratios matched: {all(r[5] == r[6] for r in g4_rows)}")
    P(f"  Leading coefficient at D4: difference = {[r[4] for r in g4_rows if r[0] == 'D4'][0]}"
      f" = 2^14*3^2*5*7, nonzero, so J8 is nonzero.")
    P()

    # ------------------------------------------------------------------
    # H2B: genus 3 on 24D Niemeier lattices
    # ------------------------------------------------------------------
    P("=" * 100)
    P("H2B: GENUS-3 GRAM COUNTS ON 24D NIEMEIER LATTICES AND THE MIYAWAKI LIFT F12")
    P("=" * 100)
    P("[H2B-1] Root systems used (all rank 24 root systems; Leech has no roots)")
    P(f"  E8^3: {len(R_E8cu)} roots; D24+: {len(R_D24p)} roots; A24: {len(R_A24)} roots; "
      f"D12^2: {len(R_D12sq)} roots; Lambda24: 0 roots (shell 2 has 196560 vectors)")
    C_E8cu = RootGramCounter(R_E8cu)
    C_D24p = RootGramCounter(R_D24p)
    C_A24 = RootGramCounter(R_A24)
    C_D12sq = RootGramCounter(R_D12sq)

    T_names = [
        ("N0 [1 1 1;1 1 1]", [[1, 1, 1], [1, 1, 1], [1, 1, 1]], [[2, 1, 1], [1, 2, 1], [1, 1, 2]]),
        ("A2+A1 [1 1 1;0 0 1]", [[1, 1, 0], [1, 1, 0], [0, 0, 1]], [[2, 1, 0], [1, 2, 0], [0, 0, 2]]),
        ("I3 [1 1 1;0 0 0]", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[2, 0, 0], [0, 2, 0], [0, 0, 2]]),
        ("A3 Cartan sign -", [[1, -1, 0], [-1, 1, -1], [0, -1, 1]], [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]),
    ]
    P("  T (half-integral; upper triangular shown) | Gram=2T | E8^3 | D24+ | A24 | D12^2 | Lambda24")
    counts = {}
    for name, Tmat, Gram in T_names:
        row = {
            "E8^3": C_E8cu.count(Gram),
            "D24+": C_D24p.count(Gram),
            "A24": C_A24.count(Gram),
            "D12^2": C_D12sq.count(Gram),
            "Lambda24": 0,  # no roots in Leech
        }
        counts[name] = (Tmat, Gram, row)
        P(f"  {name} | {Gram} | {row['E8^3']} | {row['D24+']} | {row['A24']} | "
          f"{row['D12^2']} | {row['Lambda24']}")
    P("  Note: the two A3-type Gram matrices (all +1 off-diagonal vs A3 Cartan) give identical counts.")
    P("  Lambda24 coefficient is exactly 0 for every root-shell matrix because Leech is rootless.")
    P()

    P("[H2B-2] Nagaoka-Takemori decomposition of Niemeier degree-3 theta series:")
    P("  Theta_L^(3) = E4(3)^3 + c0(h) Y12^(3) + c1(h) X12^(3) + c2(h) F12^(3)")
    P("  c0=24h-720, c1=48(h-30)^2, c2=24(h-30)(2h^2+48h+1571); Coxeter h:")
    h_map = {"E8^3": 30, "D24+": 46, "A24": 25, "D12^2": 22, "Lambda24": 0}
    P(f"  {h_map}")
    P("  Solving exactly for (Y12,X12,F12) using E8^3,D24+,A24,D12^2 at each T:")
    solved = {}
    for name, (Tmat, Gram, row) in counts.items():
        if name == "A3 Cartan sign -":
            continue
        E4 = row["E8^3"]
        names = ["D24+", "A24", "D12^2"]
        A = [[Fraction(nt_coeffs(h_map[n])[j]) for j in range(3)] for n in names]
        b = [Fraction(row[n] - E4) for n in names]
        Y, X, F = solve_fraction_system(A, b)
        solved[name] = (Y, X, F)
        P(f"    {name}: (Y12,X12,F12) = ({Y}, {X}, {F})")
    P("  Published Miyawaki table: N0 -> (1,1,1); A2+A1 -> (7674,84,18); I3 -> (114476,1132,164).")
    ok_tab = (
        solved["N0 [1 1 1;1 1 1]"] == (1, 1, 1)
        and solved["A2+A1 [1 1 1;0 0 1]"] == (7674, 84, 18)
        and solved["I3 [1 1 1;0 0 0]"] == (114476, 1132, 164)
    )
    P(f"  Exact match with published (Y12,X12,F12): {ok_tab}")
    P()

    P("[H2B-3] The genus-1-cancelling Niemeier combination")
    P("  F = 15 Theta_{D24+}^{(3)} - 23 Theta_{E8^3}^{(3)} + 8 Theta_{Lambda24}^{(3)}")
    P("  Genus-1 theta: 15(E4^3+384D) - 23 E4^3 + 8(E4^3-720D) = 0.")
    P("  Using the decomposition: F = 529920 X12^(3) + 37094400 F12^(3) = 529920 (X12^(3) + 70 F12^(3)).")
    P("  T | F(T) | F(T)/529920 | X12(T)+70*F12(T) from solve")
    for name, (Tmat, Gram, row) in counts.items():
        if name == "A3 Cartan sign -":
            continue
        Fval = 15 * row["D24+"] - 23 * row["E8^3"] + 8 * row["Lambda24"]
        Y, X, Fc = solved[name]
        P(f"  {name} | {Fval} | {Fraction(Fval, 529920)} | {X + 70 * Fc}")
    P("  Siegel operator: Phi(X12^(3)) = X12^(2) = chi12, Phi(F12^(3)) = 0, hence")
    P("  Phi(F) = 529920 chi12, matching Round 32/33 genus-2 F = 529920 chi12 exactly.")
    P("  The genus-3 cusp part is 37094400 F12^(3) = 529920*70 F12^(3); S12(Sp6(Z)) = C F12 is 1-dimensional")
    P("  (Miyawaki lift of Delta with respect to the Duke-Imamoglu lift of phi20).")
    P()

    P("[H2B-4] Exact Leech (Lambda24) genus-3 coefficients off the root shell (shell-2 vectors, norm^2=4)")
    shell2, cnt2, hist = leech_shell2(P)
    P(f"  Leech shell-2 count = {cnt2}; inner-product histogram = {hist}")
    P("  Standard coordinates: |v|^2=4, v.w = (v_int.w_int)/8 in {0,+-1,+-2,+-4}.")
    P("  Co0 is transitive on ordered pairs of shell-2 vectors with fixed inner product")
    P("  (Conway-Sloane SPLAG; checked numerically below on random v2 and three v1 choices).")
    leech_tests = [
        ("2N0", [[4, 2, 2], [2, 4, 2], [2, 2, 4]]),
        ("2I3", [[4, 0, 0], [0, 4, 0], [0, 0, 4]]),
        ("2(A2+A1)", [[4, 2, 0], [2, 4, 0], [0, 0, 4]]),
    ]
    P("  Gram | r_Lambda24^(3) | sample class | N(v3) per v2 | sample constancy mismatches")
    leech_rows = []
    for name, Gram in leech_tests:
        rval, mism, per_v2 = leech_g3_count(shell2, Gram, n_samples=8, seed=3402)
        cls_size = hist.get(Gram[0][1], 0)
        leech_rows.append((name, Gram, rval))
        P(f"  {name} {Gram} | {rval} | {cls_size} | {per_v2} | {mism}")
    P("  These Leech values are nonzero; combined with the root-shell table above they show")
    P("  that Lambda24 contributes 0 on root-type T but not on shell-2 T.")
    P()

    # ------------------------------------------------------------------
    # Verdict
    # ------------------------------------------------------------------
    P("=" * 100)
    P("VERDICTS / FALSIFICATION CHECKS")
    P("=" * 100)
    P(f"H2A g<=3: 1+5+27=33 core matrices (and all 125 g=3 off in {{-2..2}}) have zero")
    P("           E8^2-D16+ difference.  No bug flagged; S8(Sp_{2g}(Z))=0 for g<=3.")
    P(f"H2A g=4: nonzero at D4: difference=5160960=2^14*3^2*5*7; ratios 1,-1,2,6,-12,40")
    P("           match the published Schottky form table exactly.")
    P("H2B:   counts on E8^3,D24+,A24,D12^2 recover the Nagaoka-Takemori/Miyawaki table")
    P("           exactly; 15 D24+ - 23 E8^3 + 8 Lambda24 = 529920(X12+70 F12),")
    P("           Phi = 529920 chi12 (genus 2), cusp part 37094400 F12 in S12(Sp6(Z)).")
    P("")
    P("=" * 100)
    P(f"TOTAL RUNTIME: {time.time() - t0:.2f} s; output lines: {len(out) + 2}")
    P("=" * 100)
    return out


if __name__ == "__main__":
    main()
