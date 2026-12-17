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


# Entries of the first correction, two outer coefficients, the first
# primitive, the outer scale, two inner coefficients and the inner scale.
free = [6,7,19,22]


def linear(f):
    ends = [(1,base(f,1),8,19),(0,base(f,0),20,22)]

    def column(i):
        u = idrow(8,i)
        N = idrow(9,i-10)
        e = add(mul(f,der(N)),sc(mul(der(f),N),-3),sc(mul(f,u),-1))
        rows = [at(e,j) for j in range(15)]
        g = mul(f,f,u)
        for root,(S,r,a,c),o,k in ends:
            b = int(i == o)
            d = int(i == o+1)
            T = ([3*diag(g,8+j,1) for j in range(5)] if root
                 else [R(0),3*at(g,4),R(0),3*at(g,5),R(0)])
            rows += [T[0], T[1]-3*S[0]*int(i == k), T[2]-105*r*T[1],
                     2*T[3]-120*r*T[2]-90*a*T[1]-12*b*S[0],
                     3*T[4]-135*r*T[3]-105*a*T[2]-13*b*S[1]-75*c*T[1]-126*d*S[0]]
        return rows

    active = [i for i in range(23) if i not in free]
    E,I = reduce_columns([column(i) for i in range(23)],active+free)
    assert I == active
    U = [idrow(4,free.index(i)) if i in free else [-E[I.index(i)][j] for j in free]
         for i in range(23)]
    W = [[] if i in free else E[I.index(i)][23:] for i in range(23)]
    return U,W


def emit_linear(U,W):
    s = """module

public import J2.MixedOrbit.Regular
public import J2.OuterFour.Linear

/-! # Nineteen pivots of the two-centre linear system -/

@[expose] public section
namespace J2.MixedOrbit.Data
open J2.Dense OuterFour.Encoded

def outerLinear :=
  linear profile (.slots 0 7) (.slots 10 8) (.lit outerRate) (.lit outerAccel)
    (.input 8) (.lit outerThird) (.input 9) (.input 19)

def innerLinear : List Term :=
  let Z := innerTop profile
  let Y := innerLin profile (.slots 0 7)
  let r := Term.lit innerRate
  let a := Term.lit innerAccel
  let c := Term.lit innerThird
  [0,Y 0-3*Z 0*Term.input 22,Y 1-r*105*Y 0,
   2*Y 2-(r*120*Y 1+a*90*Y 0+Term.input 20*12*Z 0),
   3*Y 3-(r*135*Y 2+a*105*Y 1+Term.input 20*13*Z 1+c*75*Y 0+Term.input 21*126*Z 0)]

def linearSystem := outerLinear++innerLinear

def freeVars : List Term := [.input 6,.input 7,.input 19,.input 22]

def linCoeffs : List (List ℕ) := """+matrix(U)+"""

def linValue (i : ℕ) := Term.dot freeVars (linCoeffs[i]?.getD [])
def linTarget (i : ℕ) := Term.input i-linValue i

private def linWeights : List (List ℕ) := """+matrix(W)+"""

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem linearCheck :
    Term.check rules linearSystem (Term.block 23 linTarget) linWeights = true := by
  decide +kernel

theorem recover {K : Type*} [Field K] [CharP K 61] {E : Term.Env K}
    (hx : val E.x modulus = 0) (h : Term.Holds E linearSystem) :
    ∀ i < 23, E.z i = Term.eval E (linValue i) := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have ht := Term.holds_block.mp (h.solve (valid hx) linearCheck)
  intro i hi
  have he := ht i hi
  rwa [linTarget,Term.eval_sub,Term.eval_input _ (by omega),sub_eq_zero] at he

end J2.MixedOrbit.Data
"""
    (out / "Recovery.lean").write_text(s)


# Monomials in u6,u7 and the two scales. The order fixes two convenient
# pivots that can be used without dividing by any of the four unknowns.
pairs = [(0,0),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3),(2,2),(2,3),(3,3)]


def quadratic(z,w,y,f,U):
    X = [R(0),R(1)]
    vbase = mul(X,pw([R(-1),R(1)],2),[-z,R(1)])
    u = list(zip(*U[:8]))
    ends = [(1,base(f,1),8,2,w),(0,base(f,0),20,3,y)]

    def column(M,v,uu,D=0):
        e = add(mul(f,add(M,sc(mul(X,der(M)),2))),sc(mul(X,der(f),M),-7),
                sc(mul(f,v),-4),sc(mul(f,X,uu),5))
        g = add(sc(mul(X,v),4),sc(mul(X,X,uu),-1),
                sc(mul(f,add(mul(X,der(f)),sc(f,-1))),4*D))
        rows = [at(e,j) for j in range(31)]+[at(g,j) for j in range(9,17)]
        A = mul(f,add(v,mul(X,uu)))
        for root,(_,r,a,c),_,_,_ in ends:
            T = ([3*diag(A,6+j) for j in range(4)] if root
                 else [3*at(A,3),R(0),3*at(A,4),R(0)])
            rows += [T[0],T[1]-66*r*T[0],2*T[2]-81*r*T[1]-54*a*T[0],
                     3*T[3]-96*r*T[2]-69*a*T[1]-42*c*T[0]]
        return rows

    cols = [column(idrow(25,i),[],[]) for i in range(25)]
    cols += [column([],mul(vbase,pw(X,i)),[]) for i in range(12)]
    cols.append(column([],[],[],1))
    for i,j in pairs:
        q = column([],[],sc(mul(u[i],u[j]),2 if i != j else 1))
        for root,(t,r,a,c),o,k,ratio in ends:
            if k in (i,j):
                b = U[o][i+j-k]
                d = U[o+1][i+j-k]
                q[-2-4*root] -= 9*b*(3*t[0])
                q[-1-4*root] -= 10*b*(105*r*3*t[0])+93*d*(3*t[0])
                if i == j:
                    q[-4-4*root] -= 3*t[0]*(1+ratio)
        cols.append(q)
    E,I = reduce_columns(cols)
    assert I == [*range(39),41]
    solved = [[-t for t in row[38:48]] for row in E[25:38]]
    equations = [row[38:48] for row in E[38:40]]
    weights = [row[48:] for row in E[25:40]]
    return solved,equations,weights


def terms(mons):
    def item(m):
        return "*".join(f"Term.input {free[j]}" for j in m)
    return "[\n  "+",\n  ".join(map(item,mons))+"]"


def emit_quadratic(D,Q,W):
    s = """module

public import J2.MixedOrbit.Recovery
public import J2.OuterFour.Quadratic

/-! # Determination of the quadratic correction and two relations among the four parameters -/

@[expose] public section
namespace J2.MixedOrbit.Data
open J2.Dense OuterFour.Encoded

def solved : Sequence := fun i => if i ≤ 7 then linValue i else 0
def corr := common.prod (.slots 48 11)

def outerQuad :=
  quadratic profile solved corr (.slots 23 24) (.lit outerRate) (.lit outerAccel)
    (linValue 8) (.lit outerThird) (linValue 9) (.input 19) (.input 60) (.lit outerRatio)

def insideQuad : List Term :=
  let Z := innerTop profile
  let Y := innerLin profile solved
  let X := innerQuad profile solved corr
  let r := Term.lit innerRate
  let a := Term.lit innerAccel
  let c := Term.lit innerThird
  let s := Term.input 22
  [X 0-3*Z 0*s*s*(1+Term.lit innerRatio),X 1-r*66*X 0,
   2*X 2-(r*81*X 1+a*54*X 0+linValue 20*9*Y 0),
   3*X 3-(r*96*X 2+a*69*X 1+linValue 20*10*Y 1+c*42*X 0+linValue 21*93*Y 0)]

def quadSystem := outerQuad++insideQuad

def pairs : List Term := """+terms(pairs)+"""

def quadCoeffs : List (List ℕ) := """+matrix(D+Q)+"""

def quadValue (i : ℕ) := Term.dot pairs (quadCoeffs[i]?.getD [])

def quadTarget (i : ℕ) :=
  if i < 13 then Term.input (48+i)-quadValue i else quadValue i

private def quadWeights : List (List ℕ) := """+matrix(W)+"""

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
private theorem quadCheck :
    Term.check rules quadSystem (Term.block 15 quadTarget) quadWeights = true := by
  decide +kernel

theorem recover_quad {K : Type*} [Field K] [CharP K 61] {E : Term.Env K}
    (hx : val E.x modulus = 0) (h : Term.Holds E quadSystem) :
    (∀ i < 13, E.z (48+i) = Term.eval E (quadValue i)) ∧
    Term.eval E (quadValue 13) = 0 ∧ Term.eval E (quadValue 14) = 0 := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have ht := Term.holds_block.mp (h.solve (valid hx) quadCheck)
  refine ⟨fun i hi => ?_,ht 13 (by decide),ht 14 (by decide)⟩
  have he := ht i (by omega)
  rwa [quadTarget,ite_eq_left hi,Term.eval_sub,Term.eval_input _ (by omega),sub_eq_zero] at he

end J2.MixedOrbit.Data
"""
    (out / "Pivots.lean").write_text(s)


triples = list(powers(range(4),3))


def cubic(z,w,y,f,U,D):
    X = [R(0),R(1)]
    u = list(zip(*U[:8]))
    vbase = mul(X,pw([R(-1),R(1)],2),[-z,R(1)])
    v = [mul(vbase,c) for c in zip(*D[:12])]
    ends = [(1,base(f,1),8,2,w),(0,base(f,0),20,3,y)]

    def column(tail,T,m=()):
        ud,uuu,uv = [],[],[]
        if m:
            scale = [0,1,3,6][len(set(m))]
            uuu = sc(mul(*(u[i] for i in m)),scale)
            for i in set(m):
                j = list(m)
                j.remove(i)
                k = pairs.index(tuple(j))
                ud = add(ud,sc(der(u[i]),D[12][k]))
                uv = add(uv,mul(u[i],v[k]))
        h = add(tail,sc(mul(f,f,ud),-1))
        e = add(mul(f,der(T)),sc(mul(der(f),T),-4),
                mul(f,add(mul(X,uuu),sc(uv,-2),h)))
        P = add(mul(X,uuu),sc(uv,6),sc(h,3))
        rows = [at(e,i) for i in range(30)]
        for root,(t,r,a,c),o,j,ratio in ends:
            dots = ([diag(P,i,1) for i in range(7)] if root
                    else [R(0),at(P,0),R(0),at(P,1),R(0),at(P,2),R(0)])
            A = dots[3:]
            b,d,B = R(0),R(0),R(0)
            if m.count(j) >= 2:
                l = sum(m)-2*j
                b = U[o][l]*3*t[0]*(1+ratio)
                d = U[o+1][l]*3*t[0]*(1+ratio)
                if l == j:
                    B = t[0]*(23+42*ratio+30*ratio**2)
            rows += dots[:3]+[11*A[0]-B,A[1]-27*r*A[0],
                              2*A[2]-42*r*A[1]-18*a*A[0]-6*b,
                              3*A[3]-57*r*A[2]-33*a*A[1]-7*66*r*b-9*c*A[0]-60*d]
        rows.append(val(h,z))
        return rows

    cols = [column(idrow(11,i),[]) for i in range(11)]
    cols += [column([],idrow(24,i)) for i in range(24)]
    cols += [column([],[],m) for m in triples]
    E,I = reduce_columns(cols)
    assert I[:35] == list(range(35)) and len(I) == 37, I
    C = [row[35:55] for row in E[35:37]]
    W = [row[55:] for row in E[35:37]]
    # Compute partial sums over low and high coefficients of the primitive
    # separately, then combine them with the local expansions.
    def partial(lo,hi):
        return [[sum((w*v for w,v in zip(row[lo:hi],col[lo:hi])),R(0))
                 for col in cols] for row in W]
    return C,W,[partial(0,18),partial(18,30)]


def emit_cubic(C,W,mid):
    low = [row[:18] for row in W]
    high = [row[18:30] for row in W]
    # Reuse each of the two goals once from lowRows and once from highRows.
    last = [idrow(2,k)*2+row[30:] for k,row in enumerate(W)]
    s = """module

public import J2.MixedOrbit.Third

/-! # Two cubic consequences of the third primitive and the three local expansions -/

@[expose] public section
namespace J2.MixedOrbit.Data
open J2.Dense

def triples : List Term := """+terms(triples)+"""

def leftCubic := Term.dot triples """+codes(C[0])+"""

def rightCubic := Term.dot triples """+codes(C[1])+"""

private def support : List Term :=
  Term.block 11 (fun i => .input (61+i)) ++ Term.block 24 (fun i => .input (72+i)) ++ triples

private def lowRows : List Term :=
  [Term.dot support """+codes(mid[0][0])+""",
   Term.dot support """+codes(mid[0][1])+"""]

private def highRows : List Term :=
  [Term.dot support """+codes(mid[1][0])+""",
   Term.dot support """+codes(mid[1][1])+"""]

private def lowWeights : List (List ℕ) := """+matrix(low)+"""

private def highWeights : List (List ℕ) := """+matrix(high)+"""

private def cubeWeights : List (List ℕ) := """+matrix(last)+"""

set_option Elab.async false
set_option maxRecDepth 32768 in
set_option maxHeartbeats 75000000 in
private theorem lowCheck :
    Term.check rules (cubicSystem.take 18) lowRows lowWeights = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 75000000 in
private theorem highCheck :
    Term.check rules ((cubicSystem.take 30).drop 18) highRows highWeights = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 75000000 in
private theorem cubeCheck :
    Term.check rules (lowRows ++ highRows ++ cubicSystem.drop 30)
      [leftCubic,rightCubic] cubeWeights = true := by
  decide +kernel

def forms := [quadValue 13,quadValue 14,leftCubic,rightCubic]

theorem Assigned.forms_eq {K : Type*} [Field K] [CharP K 61] {E : Term.Env K} {s : Family K}
    (a : Assigned E s) (hx : val E.x modulus = 0) (g : Candidate E.x s) : Term.Holds E forms := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have hq := (recover_quad hx (a.quadratic hx g)).2
  have h := a.cubic hx g
  have hl : Term.Holds E (cubicSystem.take 18) := fun f hf => h f (List.mem_of_mem_take hf)
  have hh : Term.Holds E ((cubicSystem.take 30).drop 18) :=
    fun f hf => h f (List.mem_of_mem_take (List.mem_of_mem_drop hf))
  have hr : Term.Holds E (cubicSystem.drop 30) := fun f hf => h f (List.mem_of_mem_drop hf)
  have hm := Term.holds_append.mpr ⟨hl.solve (valid hx) lowCheck,hh.solve (valid hx) highCheck⟩
  have ht := Term.holds_append.mpr ⟨hm,hr⟩
  exact Term.holds_cons.mpr ⟨hq.1,Term.holds_cons.mpr
    ⟨hq.2,ht.solve (valid hx) cubeCheck⟩⟩

end J2.MixedOrbit.Data
"""
    (out / "Forms.lean").write_text(s)


def macaulay(Q,C):
    degree = 7
    basis = list(powers(range(4),degree))
    rows = []
    for monomials,forms in [(pairs,Q),(triples,C)]:
        for f in forms:
            for m in powers(range(4),degree-len(monomials[0])):
                row = {tuple(sorted(m+t)):v for t,v in zip(monomials,f)}
                rows.append([row.get(k,R(0)) for k in basis])
    for i,row in enumerate(rows):
        row.extend(idrow(len(rows),i))
    E,I = rref(rows,len(basis))
    assert len(I) == len(basis)
    return [E[basis.index((i,)*degree)][len(basis):] for i in range(4)]


def emit_nullstellensatz(Z):
    s = """module

public import J2.MixedOrbit.Forms

/-! # Degree-seven witnesses for the radical of the four homogeneous equations -/

@[expose] public section
namespace J2.MixedOrbit.Data
open J2.Dense

def fourths : List Term := """+terms(powers(range(4),4))+"""

def fifths : List Term := """+terms(powers(range(4),5))+"""

def combination (l : List (List ℕ)) : Term :=
  quadValue 13*Term.dot fifths (l[0]?.getD [])+
  quadValue 14*Term.dot fifths (l[1]?.getD [])+
  leftCubic*Term.dot fourths (l[2]?.getD [])+
  rightCubic*Term.dot fourths (l[3]?.getD [])

def powerTest (i : ℕ) (l : List (List ℕ)) :=
  ((Term.input i).power 7-combination l).test rules

private theorem radical {K : Type*} [Field K] [CharP K 61] {E : Term.Env K}
    (hx : val E.x modulus = 0) (h : Term.Holds E forms)
    {i : ℕ} {l : List (List ℕ)} (hc : powerTest i l = true) :
    Term.eval E (.input i) = 0 := by
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have he := Term.verified E (valid hx) (f := (Term.input i).power 7-combination l) hc
  simp only [forms,Term.holds_cons,Term.holds_nil,and_true] at h
  simp only [combination,Term.eval_sub,Term.eval_power,Term.eval_add,Term.eval_mul,
    h.1,h.2.1,h.2.2.1,h.2.2.2,zero_mul,add_zero,sub_zero] at he
  exact eq_zero_of_pow_eq_zero he

set_option Elab.async false
"""
    for v,row in zip(free,Z):
        w = [row[i:j] for i,j in [(0,56),(56,112),(112,147),(147,182)]]
        s += f"""
private def proof{v} : List (List ℕ) := {matrix(w)}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private theorem check{v} : powerTest {v} proof{v} = true := by decide +kernel
"""
    s += """
theorem parameters {K : Type*} [Field K] [CharP K 61] {E : Term.Env K}
    (hx : val E.x modulus = 0) (h : Term.Holds E forms) : Term.Holds E freeVars := by
  simp only [freeVars,Term.holds_cons,Term.holds_nil,and_true]
  exact ⟨radical hx h check6,radical hx h check7,radical hx h check19,radical hx h check22⟩

end J2.MixedOrbit.Data
"""
    (out / "Radical.lean").write_text(s)


if __name__ == "__main__":
    prim = primitive()
    emit_constants(prim)
    emit_angles(prim)
    z,w,y = map(R,prim[1])
    f = mul([R(0),R(0),R(1)],pw([R(-1),R(1)],4),[-z,R(1)])
    U,W = linear(f)
    emit_linear(U,W)
    D,Q,W2 = quadratic(z,w,y,f,U)
    emit_quadratic(D,Q,W2)
    C,W3,mid = cubic(z,w,y,f,U,D)
    emit_cubic(C,W3,mid)
    emit_nullstellensatz(macaulay(Q,C))
