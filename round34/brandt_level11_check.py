import sys
sys.path.insert(0, '/home/raver1975/newmath/experiments')
from fractions import Fraction
from itertools import product, combinations
from pythagorean_zeta_round31_gkp_lossy import (
    build_h3b_order, right_ideals_of_norm_p, ideal_lattice_basis, theta_qform, det_frac, qmul, bilin)

maxbasis = [(Fraction(1),0,0,0),(0,Fraction(1),0,0),
             (Fraction(1,2),0,Fraction(1,2),0),
             (0,Fraction(1,2),0,Fraction(1,2))]
Eich = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
ord_from, ord_to, G, ST = build_h3b_order(-1,-11,maxbasis,Eich)

# basis of order O in standard coords
E = [ord_from([1 if k==i else 0 for k in range(4)]) for i in range(4)]
print("O basis standard:", E)
# norm form in standard coords
def nrd(x):
    return bilin(x, x, -1, -11)
# Check G
print("Gram via bilin:", [[bilin(E[i],E[j],-1,-11) for j in range(4)] for i in range(4)])

# find nonprincipal norm-2 right ideal of O
ideals2 = right_ideals_of_norm_p(G, ST, 2)
for S in ideals2:
    B = ideal_lattice_basis(S, 2)
    A = [[sum(Fraction(B[i][aa])*G[aa][bb]*Fraction(B[j][bb])
              for aa in range(4) for bb in range(4))/2 for j in range(4)] for i in range(4)]
    th = theta_qform(A, 5)
    if th[1] == 0:
        B1 = B
        print("I1 basis (O coords):", B1)
        break

# Convert basis to standard coordinates 4-tuples of Fractions
def std_basis(B):
    return [tuple(sum(Fraction(B[r][i])*E[i][k] for i in range(4)) for k in range(4)) for r in range(4)]

Bs = [std_basis([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]), std_basis(B1)]
norms = [1, 2]

# check inner products and norm forms
def gram_std(B):
    return [[bilin(B[i],B[j],-1,-11) for j in range(4)] for i in range(4)]
print("G0:", [[str(x) for x in row] for row in gram_std(Bs[0])])
print("G1:", [[str(x) for x in row] for row in gram_std(Bs[1])])

# Multiplication by order basis e_j on O coords is ST[k][j]? STRUCT[i][j][k]: e_i * e_j = sum_k STRUCT[i][j][k] e_k.
# For I_i basis vectors B[r] in O coords: (sum_r y_r B[r]) * e_j = sum_r y_r sum_k B[r][k] * e_k * e_j? Wait B[r] are standard coords, need convert to O coords.
# Easier use standard quaternion coords: e_j std = E[j]; x * e_j = sum_r y_r (Bstd[r] * E[j]).
# Express in basis Bstd via solving rational matrix.

import sympy as sp
def right_mult_matrix(B):
    # B list of 4 standard coords, each tuple Fraction
    Bm = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in v] for v in B]).T  # columns are basis vectors
    Binv = Bm.inv()
    mats = []
    for j in range(4):
        ej = E[j]
        M = sp.Matrix(4,4, lambda r,k: sp.Rational(0))
        # columns: B[r]*ej in std coords
        for r in range(4):
            prod = qmul(B[r], ej, -1, -11)
            col = Binv * sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in prod])
            for k in range(4):
                M[k, r] = col[k]
        # check integer
        assert all(M[k,r].q == 1 for k in range(4) for r in range(4)), (j, M)
        mats.append([[int(M[k,r]) for k in range(4)] for r in range(4)])  # mats[j][r][k] = coeff of basis k from basis r * e_j
    return mats

mats = [right_mult_matrix(Bs[0]), right_mult_matrix(Bs[1])]
print("C0[0] =", mats[0][0])

def subspaces_2d(p, n=4):
    # all 2-dim subspaces of F_p^n, represented as frozenset of tuples
    # generate from RREF
    subs = set()
    # enumerate pairs of vectors, take span
    vecs = [v for v in product(range(p), repeat=n) if any(v)]
    def span(vs):
        S = set()
        for coeffs in product(range(p), repeat=len(vs)):
            w = tuple(sum(coeffs[i]*vs[i][k] for i in range(len(vs))) % p for k in range(n))
            S.add(w)
        return frozenset(S)
    seen = set()
    for i, v in enumerate(vecs):
        for w in vecs[i+1:]:
            S = span([v,w])
            if len(S) == p*p and S not in seen:
                seen.add(S)
                yield S
    return

def mat_vec_mod(M, v, p):
    return tuple(sum(M[r][k] * v[r] for r in range(4)) % p for k in range(4))

def right_ideal_subspaces(mats_i, p):
    good = []
    for S in subspaces_2d(p):
        ok = True
        for j in range(4):
            Mj = mats_i[j]
            for v in S:
                if mat_vec_mod(Mj, v, p) not in S:
                    ok = False
                    break
            if not ok: break
        if ok:
            good.append(S)
    return good

def lattice_basis_from_mod(S, B, p):
    # J = {B y : y mod p in S}; return Z-basis as rows in O coords
    # generators: p e_1..p e_4 plus lifts of basis of S
    vecs = [v for v in S if v != (0,0,0,0)]
    # find 2 independent
    chosen = None
    for i,v in enumerate(vecs):
        for w in vecs[i+1:]:
            if len(span_mod([v,w], p)) == p*p:
                chosen = [v,w]; break
        if chosen: break
    v,w = chosen
    gens = [[p,0,0,0],[0,p,0,0],[0,0,p,0],[0,0,0,p], list(v), list(w)]
    M = sp.Matrix(gens)
    from sympy.matrices.normalforms import hermite_normal_form
    HN = hermite_normal_form(M.T)
    Hmat = HN.T
    Y = [[int(x) for x in Hmat.row(i)] for i in range(Hmat.rows)]
    assert len(Y) == 4 and abs(int(sp.Matrix(Y).det())) == p*p
    # B is O-coord basis rows; J basis in O coords = Y * B
    J = [[sum(Y[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    return Y, J

def span_mod(vs, p):
    S = set()
    for coeffs in product(range(p), repeat=len(vs)):
        S.add(tuple(sum(coeffs[i]*vs[i][k] for i in range(len(vs))) % p for k in range(4)))
    return S

# theta count for a lattice basis in O coords, norm N
def count_norm(B, N, p=5, bound=3):
    # count elements x = sum y_i B_i with nrd(x) = N, y in [-bound,bound]^4
    Bstd = std_basis(B)
    cnt = 0
    for y in product(range(-bound,bound+1), repeat=4):
        x = tuple(sum(Fraction(y[i])*Bstd[i][k] for i in range(4)) for k in range(4))
        if nrd(x) == N:
            cnt += 1
    return cnt

for p in [2,3,5]:
    print(f"=== p={p} ===")
    row = []
    for i in range(2):
        subs = right_ideal_subspaces(mats[i], p)
        print(f"  class {i}: {len(subs)} right ideals of index p^2 (expect {p+1})")
        counts = {0:0, 1:0}
        for S in subs:
            Y, J = lattice_basis_from_mod(S, [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] if i==0 else B1, p)
            # J is in O coords; norm of J should be p*norms[i]
            N = p * norms[i]
            cnt = count_norm(J, N, p)
            cls = 0 if cnt > 0 else 1
            counts[cls] += 1
            # normalized theta at 2 should match class
        print(f"    class counts in row {i}: {counts}")
        row.append(counts)
    print(f"  Brandt B({p}) = [[{row[0][0]},{row[0][1]}],[{row[1][0]},{row[1][1]}]]")
