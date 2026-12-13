"""Exact elimination for the cubic and octic at the (84,224) crossing.

All coefficients in the first chart are rational. In the other chart
the proof keeps the cubic relation as an equation and gives explicit
multipliers for each use of it, without choosing a root.
"""
from fractions import Fraction
from math import comb
from pathlib import Path
from linear import prime_labels, combine, product, expand, clear, literal, lean_list

OUT = Path(__file__).resolve().parents[2] / 'J2' / 'TwoTwentyFour' / 'First'
labels = prime_labels()
B, A, T, H, W, L = labels[300:306]


def slot(e, i, j):
    return labels[(0 if e == 3 else 100)+10*i+j]


b = slot(3,0,1)
tau = slot(8,1,7)


def grid(o, e, i, j):
    if i+j > e or (not i and 4*j < e):
        return 0
    if i == 0:
        if j == e or (not o and e == 3 and j == 1):
            return 1
        if e == 3 and j == 2:
            return int(o)
    return slot(e,i,j)


def layer(o, n):
    variables, rows = [], {}
    for e in [3,8]:
        for j in range(e-n+1):
            x = grid(o,e,n,j)
            if x > 1 and x != b:
                variables.append(x)
            if not n or n+4*j >= e:
                continue
            row = []
            for a in range(n//3+1):
                for k in range((n-3*a)//2+1):
                    i,l = n-3*a-2*k,j+a+k
                    m = grid(o,e,i,l)
                    if m:
                        row.append((m,A**a*B**k,(-1)**(a+k)*comb(l,k)*comb(l-k,a)))
            rows[(n,16 if e == 3 else 32+j)] = row
    source = {0:L,2:B,3:A,4:T,8:H,9:W}
    if n in source:
        variables.append(source[n])
    drift = [(0,1,1),(2,0,B),(3,0,A),(4,0,T)]
    for j in range(11-n,0,-1):
        row = []
        for i in range(n+1):
            for k in range(j+1):
                x,y = grid(o,3,i,k),grid(o,8,n-i,j-k)
                w = (3-i)*(j-k)-(8-n+i)*k
                if x*y*w:
                    row.append((x,y,w))
        for i,k,x in drift:
            for i2,k2,y in drift:
                if (i+i2,k+k2+1) == (n,j):
                    row.append((L,x*y,-1))
        if j==1 and n in (8,9):
            row.append((1,source[n],-1))
        rows[n,j] = row
    for d,x,y in [(4,B,B),(5,A,B),(6,B,T),(6,A,A),(6,B,B**2),(7,A,T),(7,A,B**2),(8,T,T)]:
        if n==d:
            variables.insert(0,x*y)
            rows[x,y] = [(x*y,1,1),(x,y,-1)]
    return rows,variables


def parts(m):
    i=0
    while m%b==0:
        m//=b
        i+=1
    return m,i


def mul_monomial(d,c,k=1):
    return {m*k:a*c for m,a in d.items()}


def parse(rows,db):
    lines,eqs=[],[]
    for (i,j),row in rows.items():
        d,f=expand(db,row)
        if f:
            lines.append((i,j,d))
            eqs.append(f)
    return lines,eqs


def insert(base,f,z,key):
    f,z=f.copy(),z.copy()
    for x,(h,k) in base.items():
        if x in f:
            c=-f[x]
            combine(f,c,h)
            combine(z,c,k)
    if f:
        x=min(f,key=key)
        c=Fraction(1,f[x])
        base[x]=mul_monomial(f,c),mul_monomial(z,c)


def solve(base,x):
    f,z={x:1},{}
    for y,(h,k) in base.items():
        if y in f:
            c=f[y]
            combine(f,-c,h)
            combine(z,c,k)
    if x in f:
        return None
    d,p=clear(f)
    e,q=clear(mul_monomial(z,-d))
    return (x,d,p),(e,[(i,m,z) for (i,m),z in sorted(q.items())])


def prepare(o,n,db):
    rows,vs=layer(o,n)
    # The last row gives the cubic relation, after lookup of b^3.
    if o and n:
        rows[b**2,b]=[(b**3,1,1),(b**2,b,-1)]
    lines,eqs=parse(rows,db)
    if n==0 and o:
        vs.append(b**3)
    index={v:i for i,v in enumerate(vs)}
    base={}
    def key(m):
        y,l=parts(m)
        return (index.get(y,len(vs)), y, -l)
    def shifts():
        for i,f in enumerate(eqs):
            for j in range(1 if not o else (8 if not n else 3)):
                yield i,f,b**j
    for i,f,g in shifts():
        if o and n and i==len(eqs)-1:
            continue
        h=mul_monomial(f,1,g)
        z={(i,g):1}
        if n and o:
            for m in list(h):
                v,j=parts(m)
                for k in range(j-3,-1,-1):
                    w=v*b**k
                    if w*b**3 in h:
                        c=-Fraction(h[w*b**3],eqs[-1][b**3])
                        combine(h,c,mul_monomial(eqs[-1],1,w))
                        combine(z,c,{(len(eqs)-1,w):1})
        insert(base,h,z,key)
    return vs,lines,base


def certificate(o):
    db, steps = [], []
    for n in range(10):
        vs,lines,base = prepare(o,n,db)
        fresh = [f for x in vs if (f := solve(base,x))]
        db = [f[0] for f in fresh]+db
        steps.append((n,lines,fresh))
    assert db[0] == (W,1,{})
    # Retain only facts used to prove the vanishing of the actual ninth source.
    needed = {W}
    result = []
    for n,lines,fresh in reversed(steps):
        rows = layer(o,n)[0]
        rows[b**2,b] = [(b**3,1,1),(b**2,b,-1)]
        keep = [f for f in fresh if f[0][0] in needed]
        if not keep:
            continue
        used = sorted({i for _,(_,cs) in keep for i,_,_ in cs})
        for i in used:
            u,v,_ = lines[i]
            for x,y,_ in rows[u,v]:
                needed.update((x,y))
        facts = [f for f,_ in keep]
        certs = [(e,[(used.index(i),m,c) for i,m,c in cs]) for _,(e,cs) in keep]
        result.append((n,[lines[i] for i in used],facts,certs))
    return reversed(result)


def generate(o):
    flag = 'true' if o else 'false'
    name = 'Cubic' if o else 'Rational'
    header = f"""module

public import J2.TwoTwentyFour.First.Grid

/-! # Exact elimination in the {name.lower()} case
Generated by tools/certificates/generate224_first.py. -/

@[expose] public section
namespace J2.TwoTwentyFour.First.{name}
open Check

set_option maxHeartbeats 0
set_option maxRecDepth 16000

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
"""
    db,proof = '[]','(Check.start σ)'
    for n,lines,fresh,cs in certificate(o):
        header += f"""
def lines{n} : Lines := {literal(lines)}
def fresh{n} : Book := {lean_list(fresh)}
def certs{n} : List Cert := {lean_list(cs)}
def db{n} := fresh{n} ++ {db}

theorem stage{n} : stage (system {flag}) {db} lines{n} fresh{n} certs{n} = true := by
  decide +kernel

theorem holds{n} (h : Solution σ (system {flag})) : Holds σ db{n} :=
  h.step {proof} stage{n}
"""
        db,proof = f'db{n}',f'(holds{n} h)'
    header += f"""
theorem vanish (h : Solution σ (system {flag})) : value σ W = 0 :=
  (holds9 h).reduced (c := (1,[(0,1,1)])) (by decide +kernel)

end J2.TwoTwentyFour.First.{name}
"""
    (OUT/(name+'.lean')).write_text(header)


if __name__ == '__main__':
    generate(False)
    generate(True)
