"""Witnesses for the first three diagonals over the cubic coefficient algebra."""
from generate288_cubic import eliminate, series, out, X
from finite_rows import (R, setup, reciprocal, mul, pw, diag, der, add, at, sc,
                         idrow, reduce_columns, matrix, codes)


def base(H):
    Y = [R(-1),R(1)]
    f = mul(pw(Y,4),H)
    S = [diag(pw(f,3),12+i) for i in range(4)]
    r = S[1]/(144*S[0])
    a = (2*S[2]-159*r*S[1])/(126*S[0])
    c = (3*S[3]-174*r*S[2]-141*a*S[1])/(108*S[0])
    return f,S,r,a,c


def start(H):
    f,S,r,a,c = base(H)
    inv,n = reciprocal()
    s = f"""module

public import J2.CubicOrbit.Projection
public import J2.Dense.View

/-! # Constants for the reduced three-diagonal system in characteristic 61 -/

@[expose] public section
namespace J2.CubicOrbit.Data
open J2.Dense

def rules : Rules := ⟨61,encode modulus,encode {inv},{n}⟩

"""
    for name, val in zip(["rate","accel","third","invTop","invLast"],
                         [r,a,c,1/S[0],1/H[0]]):
        s += f"def {name} : ℕ := {val.code()}\n"
    s += "\nend J2.CubicOrbit.Data\n"
    (out / "Constants.lean").write_text(s)


if __name__ == "__main__":
    (m,b,c),_ = eliminate(*series())
    setup(61,m)
    H = [R(c), R(b), R(X), R(1)]
    start(H)
