"""A single certificate for the five simple orbits in the 288-216-100 chart.

Use labels 2,3,5 for the cubic coefficients, 7 for the angular invariant
and 11 for the middle coefficient of the quadratic.  The linear algebra
below is only a search for an identity.  Lean checks the polynomial
division and the full identity in five variables over characteristic 17.
"""
from itertools import product as tuples
from pathlib import Path

from flint import nmod_mat, nmod_poly
from linear import combine, lean_list, literal, product

P = 17
R, U = 7, 11
Z = nmod_poly([], P)
X = nmod_poly([0, 1], P)
H = X**4+2*X**3+8*X**2+7*X+13
out = Path(__file__).resolve().parents[2] / "J2/FivePairs"
quartic = {R**4:1, R**3:2, R**2:8, R:7, 1:13}
shapes = {U**5:3, U**3:16, U:11}
f = [{1:1}, {U:15}, {U**2:7,1:11}, {U**3:11,U:9}, {U**4:7,1:8}]
g = [{1:1}, {U:1}, {1:1}]
cubic = [{1:1}, {2:1}, {3:1}, {5:1}]


def clean(t):
    return {m:a%P for m,a in t.items() if a%P}


def division():
    """Divide the reciprocal of 3r D^3+g by the monic reciprocal of f."""
    terms = [dict(t) for t in g] + [{} for _ in range(7)]
    for i,j,k in tuples(range(4), repeat=3):
        m = R*[1,2,3,5][i]*[1,2,3,5][j]*[1,2,3,5][k]
        combine(terms[i+j+k],3,{m:1})
    q = []
    for i in range(6):
        q.append(clean(terms[i]))
        for j,a in enumerate(f):
            combine(terms[i+j],-1,product(a,q[-1]))
    return q[::-1], list(map(clean,terms[6:]))[::-1]


def split(m, x):
    i = 0
    while m%x == 0:
        m //= x
        i += 1
    return m,i


def cells(t):
    """Pack the u and r exponents, using base 64 as in Check.Lanes."""
    ans = {}
    for m,a in t.items():
        m,i = split(m,U)
        m,j = split(m,R)
        assert i < 40
        arr = ans.setdefault(m,[])
        arr += [0]*(j+1-len(arr))
        arr[j] += (a%P) << (6*i)
    return sorted(ans.items())


def specialize(row, u):
    out = {}
    for m,a in row.items():
        m,i = split(m,U)
        m,j = split(m,R)
        out[m] = (out.get(m,Z) + a*X**j*u**i)%H
    return out


def shapes_in_extension():
    """Interpolate the five solutions as a polynomial in u."""
    t = (X**2 + X**(2*P**2)) % H
    vals = [a+b*t for a,b in tuples(range(P),repeat=2)]
    return [u for u in vals if not (3*u**5+16*u**3+11*u)%H]


def monomials(n):
    return sorted(2**a*3**b*5**c for a,b,c in tuples(range(n+1),repeat=3) if a+b+c <= n)


def matrix(rows, u):
    """Degree nine Macaulay system of the four cubic remainders."""
    basis = monomials(9)
    shifted = monomials(6)
    col = 4*len(shifted)*len(rows)
    A = nmod_mat(4*len(basis), col+1, P)
    A[0,col] = P-1
    loc = {m:4*i for i,m in enumerate(basis)}
    for i,poly in enumerate(rows):
        blocks = {t:[list((coef*X**j)%H) for j in range(4)]
                  for t,coef in specialize(poly,u).items()}
        for j,m in enumerate(shifted):
            idx = 4*(i*len(shifted)+j)
            for t,v in blocks.items():
                for k,cs in enumerate(v):
                    for l,c in enumerate(cs):
                        A[loc[m*t]+l,idx+k] = c
    B, rank = A.rref()
    ans = [{} for _ in rows]
    j = 0
    for i in range(rank):
        while not B[i,j]:
            j += 1
        assert j < col
        idx,t = divmod(j,4)
        k,l = divmod(idx,len(shifted))
        val = int(B[i,col])
        if val:
            ans[k][shifted[l]] = ans[k].get(shifted[l],Z)+val*X**t
    return ans


def interpolate(rows):
    roots = shapes_in_extension()
    assert len(roots) == 5
    ans = [{} for _ in rows]
    for i,u in enumerate(roots):
        proof = matrix(rows,u)
        basis = [X**0]
        den = X**0
        for j,v in enumerate(roots):
            if i == j:
                continue
            basis = [((basis[k-1] if k else Z) - v*a)%H for k,a in enumerate(basis+[Z])]
            den = den*(u-v)%H
        gcd,inv,_ = den.xgcd(H)
        assert gcd == X**0
        for ts,cs in zip(ans,proof):
            for m,c in cs.items():
                for j,y in enumerate(basis):
                    for k,a in enumerate(c*y*inv%H):
                        combine(ts,int(a),{m*U**j*R**k:1})
    return list(map(clean,ans))


def quotient(t, poly, v, degree):
    t = clean(t)
    q = {}
    lead = pow(poly[v**degree],-1,P)
    for m in sorted({m//v**i for m in t for i in range(split(m,v)[1]+1)},reverse=True):
        if m % v**degree == 0 and t.get(m,0)%P:
            n = m//v**degree
            q[n] = -lead*t[m]%P
            combine(t,q[n],{n*k:a for k,a in poly.items()})
    return clean(t),q


def certificate(rows):
    proof = interpolate(rows)
    diff = {1:1}
    for a,b in zip(rows,proof):
        combine(diff,1,product(a,b))
    diff,q1 = quotient(diff,quartic,R,4)
    diff,q2 = quotient(diff,shapes,U,5)
    assert not diff
    return proof+[q1,q2]

def write():
    q,rows = division()
    proof = certificate(rows)
    text = f"""module

public import J2.Check.Lanes.Power
public import J2.Check.Remainder

/-! # A single elimination for the five quadratic parameters

Generated by tools/certificates/generate288_five.py.  Labels 2,3,5 are the
unknown cubic coefficients, 7 is the angular invariant and 11 is the free
coefficient of the quadratic.  Both checks run in the kernel. -/

@[expose] public section
namespace J2.FivePairs.Certificate
open Check

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def first : List Check.Sum := {lean_list(f[::-1])}
def second : List Check.Sum := {lean_list([{}]*7+g)}
def third : List Check.Sum := {lean_list(cubic[::-1])}
def factor : List Check.Sum := [[(7,3)]]
def quotient : List Check.Sum := {lean_list(q)}
def remainder : List Check.Sum := {lean_list(rows)}
def angle : Check.Sum := {literal(quartic)}
def shape : Check.Sum := {literal(shapes)}

def dividend := ((Series.table factor).prod ((Series.table third).pow 3)).plus (Series.table second)

theorem division : Series.division 17 4 9 (Series.table first) dividend quotient remainder = true := by
  decide +kernel

def equations := remainder ++ [angle,shape]
"""
    names = []
    for i,poly in enumerate(proof):
        names.append(f"coeff{i}")
        text += f"\ndef coeff{i} : Lanes.Codes := {lean_list(cells(poly))}\n"
    text += f"""
def multipliers := [{','.join(names)}]

theorem identity : Lanes.provePower 17 11 7 equations 1 1 multipliers = true := by
  decide +kernel

theorem impossible {{K : Type*}} [Field K] [CharP K 17] {{σ : ℕ → K}}
    (h : Zeroes σ equations) : False := by
  have he := Lanes.power_zero h (by decide : 0 < 17) (by decide) identity
  exact one_ne_zero ((value_one σ).symm.trans he)

end J2.FivePairs.Certificate
"""
    (out/"Certificate.lean").write_text(text)


if __name__ == "__main__":
    write()
