#!/usr/bin/env python3
"""Find polynomial combinations for the three-root case in characteristic 1789.

Run from the repository root with python-flint 0.9 and a C++17 compiler.
All searches are untrusted. See docs/lean-387-jet.md for the identities.
"""
from pathlib import Path
from subprocess import run
from flint import nmod_mpoly_ctx as ctx, nmod_mat,nmod_poly
from itertools import product
import math
p=1789
ring=ctx.get(tuple("xtijkabcd"),p)
x,t,*y=ring.gens()
a=y[3:]
one=ring.constant(1); zero=ring.constant(0)
r,v,l=2*t,(1+t*t),(1-t*t)
Δ=l*r*v
z=[zero,v*v,l*l]
f=math.prod(x-i for i in z)
def dx(f):return f.derivative(0)
def at(f,u):
    return f%(x-u)
h=[at(dx(f),i) for i in z]
g=[at(dx(dx(f)),i) for i in z]
def quo(N,D):
    q,r=divmod(N,D)
    assert not r
    return q
def jet(w,b):
    ans=zero
    for i in range(3):
        Q=quo(f,x-z[i])
        ans+=Q**2*(quo(w[i],h[i]**2)+(x-z[i])*quo(b[i]*h[i]-g[i]*w[i],h[i]**3))
    return ans
def syst(m):
    """Return B, clock error divided by f^4, L, and V. Only the last three
    polynomials and the coefficient of x^5 in B enter the identities.
    """
    d=[v*l,v*r,m*r*l]
    D=sum(w*quo(f,x-i) for w,i in zip([r,l,-m*v],z))
    D2=l+r-m*v
    n=[at(dx(D),u)+e for u,e in zip(z,y[:3])]
    L=[quo(Δ**9,u**3) for u in d]
    W=[quo(Δ**6*u**3,j) for u,j in zip(d,h)]
    dL=[-(quo(5*o*w,u*Δ)+quo(2*k*w,j))/3 for w,o,u,j,k in zip(L,n,d,h,g)]
    dW=[-(quo(13*k*w,j)+quo(12*o*w,J))/10 for w,k,j,o,J in zip(W,g,h,dL,L)]
    A=sum(x**i*e for i,e in enumerate(a))
    lp=jet(L,dL)+f**2*A
    wp=jet(W,dW)
    C=quo((13*dx(f)*lp-f*dx(lp))*wp-3*f*lp*dx(wp)-13*Δ**15,f**2)
    b=[-quo(at(C,u)*d0**3,j)/7 for u,j,d0 in zip(z,h,d)]
    db=[-(quo(at(dx(C),u)*d0**3,j)+quo(7*k*e,j)+quo(6*r*e,s))/4 for u,j,k,s,r,e,d0 in zip(z,h,g,L,dL,b,d)]
    B=jet([u*Δ**6 for u in b],[u*Δ**6 for u in db])
    C=quo(C*Δ**15+(7*dx(f)*lp-f*dx(lp))*B-3*f*lp*dx(B),f**2)
    return B,C,lp,wp*Δ**15+f**2*B
def aspoly(f):return nmod_poly([int(f[(0,i)+(0,)*7]) for i in range(max(f.degrees()[1]+1,0))],p)

def wt(i):return sum(i[:3])+2*sum(i[3:])
def mon(d):
    return [e+v for v in product(range(d//2+1),repeat=4) if 2*sum(v)<=d for e in [(0,0,0)]+[tuple(int(i==j)*b for j in range(3)) for b in range(1,d-2*sum(v)+1) for i in range(3)]]
def add(a,b): return tuple(i+j for i,j in zip(a,b))

Zp=nmod_poly([],p)
pp=[aspoly(q) for q in (l,r,v)]
def get_col(c,degree=11):
    e=[{} for j in range(degree)]
    for i,vv in c.terms():
        if i[0]>=degree:continue
        e[i[0]].setdefault(i[2:],nmod_poly([],p))[i[1]]=int(vv)
    return e
def raw(m):
    B,C,_,_=syst(m)
    E=[get_col(B,6)[5]]+get_col(C,9)
    return E
def mul(e,u):
    return [(add(j,u),b) for j,b in e.items()]
def rd(f,m):
    """Eliminate products of different slope errors using the short jet."""
    w={}
    rel=[aspoly(-(l+r-m*v)*(z[i]-z[k])) for i in range(3) for k in range(3)]
    while f:
        vv,b=f.pop()
        idx=[i for i in range(3) if vv[i]]
        if len(idx)<2:
            w[vv]=w.get(vv,Zp)+b
            continue
        i,j=idx[:2]
        k=3-i-j
        for t0 in (i,j):
            u=list(vv)
            u[t0]-=1
            f.append((tuple(u),rel[t0*3+k]*b))
    return {i:j for i,j in w.items() if j}
def matrix(m,d=8):
    r=[]; s=[];E=raw(m)
    for i,e in enumerate(E):
        e=rd(list(e.items()),m)
        for u in mon(d-max(map(wt,e))):
            r.append(rd(mul(e,u),m))
            s.append((i,u))
    return r,s
def prune(A):
    """Remove common factors of the discriminant, recording the row and
    constant-column scalings for the final unscaled identity.
    """
    factors=[]
    for row in A:
        h=math.prod(u**30 for u in pp)
        for v in row.values():h=h.gcd(v)
        factors.append(h)
        for j in row:row[j]=row[j]//h
    mx={}
    for row in A:
        for j,b in row.items():mx[j]=mx.get(j, math.prod(u**30 for u in pp)).gcd(b)
    for row in A:
        for j in row:row[j]=row[j]//mx[j]
    return factors,mx[(0,)*7]
def stat(A):
    deg=[max(x.degree() for x in row.values()) for row in A]
    print(len(A),max(deg),min(deg),sum(deg),sum(deg)//len(A), sum(len(row) for row in A))
def prepare(m,name,d=8):
    A,S=matrix(m,d);prune(A);stat(A)
    C=sorted(set.union(*map(set,A)))
    with open(name,'w') as o:
        print(len(A),len(C),p,file=o)
        for k,rw in enumerate(A):
            print(len(rw),file=o)
            for key,B in rw.items():
                print(C.index(key),B.degree()+1,*list(B),file=o)
def verify(m,name,d=8):
    A,S=matrix(m,d);prune(A)
    C=sorted(set.union(*map(set,A)))
    res=[]
    with open(name) as source:
        for line in source:
            size,n,mx=map(int,line.split())
            assert n==len(A)
            X=[nmod_poly([int(v) for v in next(source).split()],p) for _ in A]
            E={v:Zp for v in C}
            for row,w in zip(A,X):
                for i,a in row.items():E[i]=E[i]+a*w
            err=[i for i in C[1:] if E[i]]
            print(size,mx,'degree',E[C[0]].degree(),'errors',len(err))
            assert not err
            res.append((X,E[C[0]]))
    if res:
        h=res[0][1]
        for _,e0 in res:h=h.gcd(e0)
        print('gcd',h.degree(),str(h.factor()[1])[:300])
    return res

zkey=(0,)*7
def solve(m,name):
    A,S=matrix(m)
    h,c=prune(A)
    H=nmod_poly([1],p)
    for v0 in h:H=H*v0//H.gcd(v0)
    R=verify(m,name)
    X,E=R[0]
    for X0,E0 in R[1:]:
        e0,U,V=E.xgcd(E0)
        if e0.degree()<E.degree():
            X=[a*U+b*V for a,b in zip(X,X0)]
            E=e0
    print('H,c,E',H.factor(),c.factor(),E.factor(),max(q.degree() for q in X))
    return [(i,u,w*(H//hh)) for (i,u),hh,w in zip(S,h,X) if w],H*c*E
def special(m,k):
    assert not aspoly(l+r-m*v)(k)
    A,S=matrix(m,10)
    C=sorted(set.union(*map(set,A)))
    M=nmod_mat([[int(e.get(i,Zp)(k)) for e in A]+[int(i==zkey)] for i in C],p)
    R,rank=M.rref()
    ans=[]
    for row in R.tolist()[:rank]:
        j=next(i for i,w in enumerate(row) if w)
        assert j<len(A)
        if row[-1]:
            ans.append((*S[j],nmod_poly([row[-1]],p)))
    print(m,k,len(A),len(C),rank,len(ans))
    return ans,nmod_poly([1],p)
def check(m,vec,target,k=None):
    A,S=matrix(m,8 if k is None else 10)
    rows=dict(zip(S,A))
    res={}
    for i,u,q in vec:
        for j,cf in rows[i,u].items():
            res[j]=res.get(j,Zp)+(cf if k is None else int(cf(k)))*q
    assert {j:x for j,x in res.items() if x}=={zkey:target}
    print('ok',len(vec),max(z.degree() for i,u,z in vec))

def pack(v0):
    return sum(int(b)<<(11*i) for i,b in enumerate(v0))
def key(e):
    return math.prod(i**b for i,b in zip((2,3,5,7,11,13,17),e))
def codes(poly):
    return "["+",".join(f"({k},{w})" for k,w in sorted((key(i),pack(b)) for i,b in poly.items() if b))+"]"
def relations(m):
    return [((2,3,5)[i]*(2,3,5)[j],
        {tuple(1 if ii==a else 0 for ii in range(7)):aspoly(-(l+r-m*v)*(z[b]-z[3-i-j])) for a,b in [(i,j),(j,i)]})
        for i,j in ((0,1),(0,2),(1,2))]
def combine(m,vec):
    E=[rd(list(e.items()),m) for e in raw(m)]
    Q=[{u:q for j,u,q in vec if j==i} for i in range(10)]
    return E,Q

def rows(m,P,n):
    return [rd(list(e.items()),m) for e in get_col(P,n)]
def initial(m):
    B,C,L,V=syst(m)
    A=sum(x**i*e for i,e in enumerate(a))
    U=L-f**2*A
    assert U.degrees()[0]<=5 and V.degrees()[0]<=11 and C.degrees()[0]<=10
    I,J,H=rows(m,U,6),rows(m,V,12),rows(m,C,11)
    assert [J[11]]+H[:9]==[rd(list(e.items()),m) for e in raw(m)]
    return I,J,H
def table(eqs):
    return "[\n    "+",\n    ".join(map(codes,eqs))+"]"
def block_data(m):
    I,J,H=initial(m)
    r='⟨'+',\n    '.join(codes(cf) for _,cf in relations(m))+'⟩'
    return f"""def cert : Block where
  rw := {r}
  loc := {table(I)}
  aux := {table(J)}
  err := {table(H)}
"""

def exceptional(m):
    """Interpolate the two special solutions and check divisibility by
    (t+6)(t+717) in every column, after subtracting the constant one.
    """
    r1,r2=-6,-717
    T=nmod_poly([0,1],p)
    fac=(T-r1)*(T-r2)
    X={}
    for k,k0 in [(r1,r2),(r2,r1)]:
        L=(T-k0)*pow(k-k0,-1,p)
        for i,u,q in special(m,k)[0]:
            X[i,u]=X.get((i,u),Zp)+q*L
    A,S=matrix(m,10)
    rows=dict(zip(S,A))
    H={zkey:nmod_poly([-1],p)}
    for iu,q in X.items():
        for j,cf in rows[iu].items():
            H[j]=H.get(j,Zp)+q*cf
    H={j:quo(cf,fac) for j,cf in H.items() if cf}
    vec=[(i,u,q) for (i,u),q in X.items() if q]
    return combine(m,vec)[1],H



def partials(m,Q,H):
    A,S=matrix(m,10)
    rows=dict(zip(S,A))
    acc={}
    extra=""
    proof="""obtain ⟨σ,hs⟩ := Block.vanish good h
  have hm := hs.exception main h.sep
  have h0 : Means σ t (load []) 0 := .nil"""
    cuts=[0,1,3,4,5,6,10]
    for j,(lo,hi) in enumerate(zip(cuts,cuts[1:])):
        prev="[]" if j==0 else "sum"+str(j)
        part=[v if lo<=i<hi else {} for i,v in enumerate(Q)]
        for i in range(lo,hi):
            for u,w in Q[i].items():
                for k,cf in rows[i,u].items():
                    acc[k]=acc.get(k,Zp)+cf*w
        extra+=f"\ndef piece{j} : Table := {table(part)}\n\n"
        if hi<10:
            extra+=f"def sum{j+1} : Codes := {codes(acc)}\n\n"
            target=f"(load sum{j+1})"
            proof+=f"\n  have h{j+1} := hs.step h{j} part{j}"
        else:
            extra+=f"def remainder : Codes := {codes(H)}\n\n"
            target="(merge (num 1) (mul extraE (load remainder)))"
            proof+=f"\n  exact hs.finish h{j} part{j} hm"
        extra+=f"theorem part{j} : cert.advance {prev} piece{j} {target} = true := by\n  decide +kernel\n"
    return extra,proof

def render(m,folder):
    vec,target=solve(m,folder/f'p387_{m}.out')
    check(m,vec,target)
    E,Q=combine(m,vec)
    T=nmod_poly([0,1],p)
    assert target==T**17*(T**4-1)**14*((T+6)*(T+717) if m==724 else 1)
    data=block_data(m)
    extra=""
    goal="targetE"
    proof="exact exclude good main h"
    if m==724:
        Q0,H=exceptional(m)
        extra,proof=partials(m,Q0,H)
        goal="(mul targetE extraE)"
    return f"""module

public import J2.ThreeEightyNine.Jet.{"Partial" if m==724 else "Eliminate"}

/-! # Three-site certificate for m = {m}

Generated by tools/certificates/generate387_jet.py. All identities are checked by the kernel.
-/

namespace J2.ThreeEightyNine.Jet.Case{m}
open Polynomial Check.Wide

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

{data}
theorem good : cert.good {m} = true := by
  decide +kernel

def multipliers : Table := {table(Q)}

theorem main : cert.test multipliers {goal} = true := by
  decide +kernel
{extra}
public theorem impossible {{K : Type*}} [Field K] [CharP K 1789] {{t y z w : K}} {{L W : K[X]}}
    (h : Input ({m} : K) t y z w L W) : False := by
  rw [show ({m}:K) = (({m}:ℕ):K) by norm_num] at h
  {proof}

end J2.ThreeEightyNine.Jet.Case{m}
"""


def write_all(folder):
    dest=Path("J2/ThreeEightyNine/Jet")
    for m in (193,241,724):
        (dest/f"Case{m}.lean").write_text(render(m,folder))

def search(folder):
    folder.mkdir(exist_ok=True, parents=True)
    exe = folder / "jet_kernel"
    run(["g++", "-O3", "-march=native", "-std=c++17",
         Path(__file__).with_name("jet_kernel.cpp"), "-o", exe], check=True)
    for m in (193, 241, 724):
        inp = folder / f"p387_{m}.in"
        out = folder / f"p387_{m}.out"
        prepare(m, inp)
        with inp.open() as src, out.open("w") as dest:
            run([exe, "1780", "3"], stdin=src, stdout=dest, check=True)
        check(m, *solve(m, out))
    for k in (-6, -717):
        check(724, *special(724, k), k)


if __name__ == "__main__":
    search(Path(".lake/tmp/jet387_search"))
    write_all(Path('.lake/tmp/jet387_search'))
