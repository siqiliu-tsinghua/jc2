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


def quadratic(H):
    coeffs,_ = linear(H)
    f,S,r,a,c = base(H)
    Z = [R(0),R(1)]
    Y = [R(-1),R(1)]
    u = [list(col) for col in zip(*coeffs[:8])]
    b,d = coeffs[8:10]
    T = [[3*diag(mul(f,f,w),9+i,1) for i in range(4)] for w in u]

    def column(i,v,uu):
        m = idrow(25,i) if i >= 0 else []
        e = add(mul(f,add(m,sc(mul(Z,der(m)),2))),sc(mul(Z,der(f),m),-7),
                sc(mul(f,v),-4),sc(mul(f,Z,uu),5))
        D = int(i == -2)
        g = add(sc(mul(Z,v),4),sc(mul(Z,Z,uu),-1),
                sc(mul(f,add(mul(Z,der(f)),sc(f,-1))),4*D))
        U = [3*diag(mul(f,add(v,mul(Z,uu))),6+j) for j in range(4)]
        q = [U[0],U[1]-66*r*U[0],2*U[2]-81*r*U[1]-54*a*U[0],
             3*U[3]-96*r*U[2]-69*a*U[1]-42*c*U[0]]
        return [at(e,j) for j in range(31)]+[at(g,j) for j in range(9,17)]+q

    # 25 coefficients of M, 11 of V, t^2, then x², xy, y², xk, yk, k², wk².
    cols = [column(i,[],[]) for i in range(25)]
    cols += [column(-1,mul(Y,Y,H,pw(Z,i)),[]) for i in range(11)]
    cols.append(column(-2,[],[]))
    for i,j in [(0,0),(0,1),(1,1),(0,2),(1,2),(2,2)]:
        v = column(-1,[],sc(mul(u[i],u[j]),2 if i != j else 1))
        for l,m in [(i,j),(j,i)] if i != j else [(i,i)]:
            v[-2] -= 9*b[l]*T[m][0]
            v[-1] -= 10*b[l]*T[m][1]+93*d[l]*T[m][0]
        if i == j == 2:
            v[-4] -= 3*S[0]
        cols.append(v)
    v = column(-1,[],[])
    v[-4] -= 3*S[0]
    cols.append(v)
    E,I = reduce_columns(cols)
    assert I == list(range(40)), I
    return [[-t for t in row[40:44]] for row in E[:40]], [row[44:] for row in E[:40]]


def emit_quadratic(H):
    sol,ws = quadratic(H)
    s = """module

public import J2.CubicOrbit.Recovery
public import J2.OuterFour.Quadratic

/-! # Elimination of the second primitive and the quadratic correction -/

@[expose] public section
namespace J2.CubicOrbit.Data
open J2.Dense OuterFour.Encoded

def solved : Sequence := fun i => if i ≤ 7 then param i else 0
def correction := ((Sequence.away 2).prod seed).prod (.slots 45 10)

def quadSystem :=
  quadratic profile solved correction (.slots 20 24) (.lit rate) (.lit accel) (param 8)
    (.lit third) (param 9) (.input 19) (.input 56) (.input 57)

def factors : ℕ → ℕ × ℕ × ℕ × ℕ
"""
    for i,row in enumerate(sol[36:],36):
        s += f"  | {i} => (" + ", ".join(str(v.code()) for v in row) + ")\n"
    s += """  | _ => (0,0,0,0)

def pivot (i : ℕ) : Term :=
  if i < 37 then .input (20+i)
  else if i = 37 then Term.input 6*Term.input 6
  else if i = 38 then Term.input 6*Term.input 7
  else Term.input 7*Term.input 7

def valueAt (i : ℕ) : Term :=
  let t := factors i
  (Term.lit t.1*Term.input 6+Term.lit t.2.1*Term.input 7+
    (Term.lit t.2.2.1+Term.lit t.2.2.2*Term.input 57)*Term.input 19)*Term.input 19

def relation (i : ℕ) := pivot i-valueAt i

private def quadWeights : List (List ℕ) := """+matrix(ws[36:])+"""

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
private theorem quadCheck :
    Term.check rules quadSystem (Term.block 4 (fun j => relation (36+j))) quadWeights = true := by
  decide +kernel

theorem recover_quad {K : Type*} [Field K] [CharP K 61] (E : Term.Env K)
    (hx : val E.x modulus = 0) (h : Term.Holds E quadSystem) :
    ∀ i < 4, Term.eval E (relation (36+i)) = 0 := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  exact Term.holds_block.mp (h.solve (valid hx) quadCheck)

end J2.CubicOrbit.Data
"""
    (out / "Pivots.lean").write_text(s)


def contract(sol):
    # Homogeneous degree four in x,y,k, with powers of w reduced modulo its quartic.
    def mons(n):
        return [(i,j) for i in range(n+1) for j in range(n+1-i)]
    # Use explicit (x,y) exponents; the missing degree goes to k.
    quartic = [48,-120,435,-440,750]
    m = [(i,j,w) for i,j in mons(4) for w in range(5)]
    def vec(src):
        return [src.get(t,R(0)) for t in m]
    cols = []
    for i,j in [(2,0),(1,1),(0,2)]:
        a,b,c,d = sol[37+2-i]
        for l,n in mons(2):
            for w in range(4):
                cols.append(vec({(i+l,j+n,w):R(1),(l+1,n,w):-a,(l,n+1,w):-b,
                                 (l,n,w):-c,(l,n,w+1):-d}))
    for i,j in mons(4):
        cols.append(vec({(i,j,w):R(c) for w,c in enumerate(quartic)}))
    rows = [v+[R(int(t==(0,0,0)))] for t,v in zip(m,map(list,zip(*cols)))]
    from finite_rows import rref
    E,I = rref(rows,len(cols))
    assert len(I)==len(m), I
    ws = [R(0)] * len(cols)
    for row,i in zip(E,I):
        ws[i] = row[-1]
    return ws


def emit_contraction(H):
    sol,_ = quadratic(H)
    ws = contract(sol)
    s = """module

public import J2.CubicOrbit.Pivots

/-! # Vanishing of the projective scale by a homogeneous degree-four identity -/

@[expose] public section
namespace J2.CubicOrbit.Data
open J2.Dense

def invariant : Term :=
  let w := Term.input 57
  750*w.power 4-440*w.power 3+435*w.power 2-120*w+48

"""
    it = iter(ws)
    for m in range(4):
        degree = 2 if m < 3 else 4
        terms = []
        for i in range(degree+1):
            for j in range(degree-i+1):
                for w in range(4 if m<3 else 1):
                    t = next(it)
                    if not t:
                        continue
                    term = f"Term.lit {t.code()}"
                    for k,n in [(6,i),(7,j),(19,degree-i-j),(57,w)]:
                        if n == 1:
                            term += f"*Term.input {k}"
                        elif n:
                            term += f"*Term.power (.input {k}) {n}"
                    terms.append(term)
        s += f"private def w{m} : Term :=\n  " + "+\n  ".join(terms) + "\n\n"
    s += """private def contract : Term :=
  Term.power (.input 19) 4 -
    (relation 37*w0+relation 38*w1+relation 39*w2+invariant*w3)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem contractionCheck : contract.test rules = true := by decide +kernel

variable {K : Type*} [Field K] [CharP K 61] {E : Term.Env K}

theorem scale_zero (hx : val E.x modulus = 0)
    (h : ∀ i < 4, Term.eval E (relation (36+i)) = 0) (hw : OuterFour.quartic (E.z 57) = 0) :
    E.z 19 = 0 := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have hi : Term.eval E invariant = 0 := by
    simp only [invariant,Term.eval_sub,Term.eval_mul,Term.eval_add,Term.eval_power,
      Term.eval_input E (by decide : 57 < 512)]
    repeat' rw [Term.eval_ofNat]
    norm_num
    exact hw
  have ht := Term.verified E (valid hx) contractionCheck
  rw [contract,Term.eval_sub,Term.eval_power,Term.eval_input E (by decide : 19 < 512)] at ht
  simp only [Term.eval_mul,Term.eval_add,h 1 (by decide),h 2 (by decide),
    h 3 (by decide),hi,zero_mul,add_zero,sub_zero] at ht
  by_contra hn
  exact pow_ne_zero 4 hn ht

end J2.CubicOrbit.Data
"""
    (out / "Contraction.lean").write_text(s)


if __name__ == "__main__":
    (m,b,c),_ = eliminate(*series())
    setup(61,m)
    H = [R(c), R(b), R(X), R(1)]
    start(H)
    emit_linear(H)
    emit_quadratic(H)
    emit_contraction(H)
