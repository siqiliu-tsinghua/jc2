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


def linear(H):
    f,S,r,a,c = base(H)

    def column(i):
        # Unknowns u[0..7], b, d, N[0..8], k.
        u = idrow(8, i)
        b = int(i == 8)
        d = int(i == 9)
        N = idrow(9, i-10)
        k = int(i == 19)
        e = add(mul(f,der(N)),sc(mul(der(f),N),-3),sc(mul(f,u),-1))
        T = [3*diag(mul(f,f,u),8+j,1) for j in range(5)]
        return [at(e,j) for j in range(15)] + [
            T[0], T[1]-3*S[0]*k, T[2]-105*r*T[1],
            2*T[3]-120*r*T[2]-90*a*T[1]-12*b*S[0],
            3*T[4]-135*r*T[3]-105*a*T[2]-13*b*S[1]-75*c*T[1]-126*d*S[0]]

    E,I = reduce_columns([column(i) for i in range(20)],
                         [*range(6),*range(8,19),6,7,19])
    assert I == [*range(6),*range(8,19)], I
    free = [6,7,19]
    out = [idrow(3,free.index(i)) if i in free
           else [-E[I.index(i)][j] for j in free] for i in range(20)]
    return out,[E[i][20:] for i in range(17)]


def emit_linear(H):
    params,ws = linear(H)
    weights = ws[:6] + [[],[]] + ws[6:] + [[]]
    s = """module

public import J2.CubicOrbit.Baseline
public import J2.OuterFour.Linear

/-! # Parametrization of the first primitive by two coefficients and the scale -/

@[expose] public section
namespace J2.CubicOrbit.Data
open J2.Dense OuterFour.Encoded

def linearSystem :=
  linear profile (.slots 0 7) (.slots 10 8) (.lit rate) (.lit accel) (.input 8)
    (.lit third) (.input 9) (.input 19)

def param : ℕ → Term
"""
    for i,(p,q,r) in enumerate(params):
        s += (f"  | {i} => Term.lit {p.code()}*Term.input 6+"
              f"Term.lit {q.code()}*Term.input 7+Term.lit {r.code()}*Term.input 19\n")
    s += """  | _ => 0

def targets := Term.block 20 (fun i => Term.input i-param i)

private def weights : List (List ℕ) := """+matrix(weights)+"""

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem linearCheck : Term.check rules linearSystem targets weights = true := by
  decide +kernel

theorem recovery {K : Type*} [Field K] [CharP K 61] (E : Term.Env K)
    (hx : val E.x modulus = 0) (h : Term.Holds E linearSystem) :
    ∀ i < 20, E.z i = Term.eval E (param i) := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have ht := h.solve (valid hx) linearCheck
  rw [targets,Term.holds_block] at ht
  intro i hi
  have he := ht i hi
  rwa [Term.eval_sub,Term.eval_input _ (by omega),sub_eq_zero] at he

end J2.CubicOrbit.Data
"""
    (out / "Recovery.lean").write_text(s)


if __name__ == "__main__":
    (m,b,c),_ = eliminate(*series())
    setup(61,m)
    H = [R(c), R(b), R(X), R(1)]
    start(H)
    emit_linear(H)
