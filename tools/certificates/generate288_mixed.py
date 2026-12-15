"""Checked witnesses for the mixed fourfold branch of 288-216-100.

Start with a single separating parameter for the position and the ordered
pair of angular ratios. All coefficients here are in characteristic 61.
"""
from functools import lru_cache
from itertools import combinations_with_replacement as powers, product
from math import comb
from pathlib import Path
from flint import nmod_mat, nmod_poly

from finite_rows import (R, setup, reciprocal, mul, pw, diag, der, add, at, sc,
                         val, idrow, reduce_columns, matrix, codes, rref, poly)

out = Path(__file__).resolve().parents[2] / "J2/MixedOrbit"
p = 61


def mother():
    # [X^16] (1-X)^9 (1-a X)^(3/2), divided by a^7.
    c = 1
    g = []
    for j in range(1,17):
        c = c*(5-2*j)*pow(2*j,-1,p) % p
        if j >= 7:
            g.append(c*comb(9,16-j))
    h = nmod_poly(g,p)
    return h*pow(int(h.leading_coefficient()),-1,p)


def primitive():
    """Matrix of multiplication by a+w+2b on the product algebra."""
    mu = mother()
    shape = nmod_poly([48,-120,435,-440,750],p)
    m = [-int(mu[i]) % p for i in range(9)]
    q = [(-int(shape[i])*pow(750,-1,p)) % p for i in range(4)]
    basis = list(product(range(9),range(4),range(4)))
    idx = {v:j for j,v in enumerate(basis)}
    n = len(basis)
    rows = []
    for v in basis:
        row = [0]*n
        for i,(factor,coefs) in enumerate([(1,m),(1,q),(2,q)]):
            w = list(v)
            if w[i]+1 < len(coefs):
                w[i] += 1
                row[idx[tuple(w)]] += factor
            else:
                for j,t in enumerate(coefs):
                    w[i] = j
                    row[idx[tuple(w)]] += factor*t
        rows.append(row)
    M = nmod_mat(rows,p)
    D = M.minpoly()
    assert D.degree() == n
    B = [[1]+[0]*(n-1)]
    for _ in range(n-1):
        B.append((nmod_mat([B[-1]],p)*M).tolist()[0])
    U = nmod_mat(B,p).inv().tolist()
    return D,[nmod_poly(U[idx[e]],p) for e in [(1,0,0),(0,1,0),(0,0,1)]]


def emit_constants(prim):
    D,roots = prim
    setup(p,D)
    inv,k = reciprocal()
    m = sum(int(x) << (6*i) for i,x in enumerate(D.coeffs()))
    s = """module

public import J2.Dense.Triples

/-! # A degree-144 separating parameter for the three reduced roots -/

@[expose] public section
namespace J2.MixedOrbit.Data
open J2.Dense

"""
    s += f"def modulus : ℕ := {m}\n"
    s += f"def rules : Rules := ⟨61,encode modulus,encode {inv},{k}⟩\n\n"
    for name,t in zip(["mu","outerRatio","innerRatio","inverseSlope"],
                      [*map(R,roots),R(D.derivative()).inv()]):
        s += f"def {name} : ℕ := {t.code()}\n"
    s += "\nend J2.MixedOrbit.Data\n"
    (out / "Constants.lean").write_text(s)


def base(f, root):
    g = pw(f,3)
    if root:
        t = [diag(g,12+j) for j in range(4)]
    else:
        t = [at(g,6),R(0),at(g,7),R(0)]
    r = t[1]/(144*t[0])
    a = (2*t[2]-159*r*t[1])/(126*t[0])
    c = (3*t[3]-174*r*t[2]-141*a*t[1])/(108*t[0])
    return t,r,a,c


def emit_angles(prim):
    D,roots = prim
    setup(p,D)
    z = R(roots[0])
    f = mul([R(0),R(0),R(1)],pw([R(-1),R(1)],4),[-z,R(1)])
    s = """module

public import J2.MixedOrbit.Read

/-! # Values on the base diagonal for the outer and inner orbits -/

@[expose] public section
namespace J2.MixedOrbit.Data

"""
    for name,root in [("outer",1),("inner",0)]:
        t,r,a,c = base(f,root)
        for suffix,x in [("Rate",r),("Accel",a),("Third",c),("Unit",1/t[0])]:
            s += f"def {name}{suffix} : ℕ := {x.code()}\n"
        s += "\n"
    s += "end J2.MixedOrbit.Data\n"
    (out / "Angles.lean").write_text(s)


if __name__ == "__main__":
    prim = primitive()
    emit_constants(prim)
    emit_angles(prim)
