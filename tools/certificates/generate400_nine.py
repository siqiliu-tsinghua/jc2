#!/usr/bin/env python3
"""Certificates for the (9,16) square source at degree 400 (track 5).

Run from the repository root with python-flint. The linear algebra only
produces proposed identities. Lean verifies them against the original rows.
Monomials in the leading algebra use a2,a3,a4 with weights 2,3,4. The next
layers use Q[1,15], Q[2,14], d3 with weights 1,2,3.
"""

from flint import nmod_poly, nmod_mat
from itertools import product
from collections import defaultdict
from math import prod
p=107

def mons(n,wt=(2,3,4)):
    if not wt:
        if n==0: yield ()
        return
    for i in range(n//wt[-1]+1):
        for rest in mons(n-wt[-1]*i,wt[:-1]):
            yield rest+(i,)

def monsum(a,b): return tuple(x+y for x,y in zip(a,b))

def summ(ds):
    c=defaultdict(int)
    for d in ds:
        for x,y in d.items(): c[x]+=y
    return {x:y%p for x,y in c.items() if y%p}

def smul(a,d):return {x:a*y%p for x,y in d.items() if a*y%p}

def shift(m,d):return {monsum(m,x):y for x,y in d.items()}

def mul(a,b):return summ(smul(y,shift(x,b)) for x,y in a.items())

def powr(a,n):
    r={(0,0,0):1}
    for _ in range(n):r=mul(r,a)
    return r
one={(0,0,0):1}
a=[one,one]+[{tuple(int(i==j) for j in range(3)):1} for i in range(3)]
b=[one]

def rel(n):return summ(smul(1+9*n-25*i,mul(a[i],b[n-i])) for i in range(1,min(n,4)+1) if n-i<len(b))
for n in range(1,8):b.append(smul(-pow(1+9*n,-1,p),rel(n)))
E={n:rel(n) for n in [8,9,10]}
wt=lambda m:2*m[0]+3*m[1]+4*m[2]

def mac(W):
    C=[m for i in reversed(range(W+1)) for m in mons(i)]
    R=[(n,m) for i in reversed(range(8,W+1)) for n in E for m in mons(i-n)]
    return C,R,[shift(m,E[n]) for n,m in R]
C,R,raw=mac(22)

def mv(C,d):return [d.get(m,0) for m in C]
T,rank=nmod_mat([mv(C,d)+[int(i==j) for j in range(len(R))] for i,d in enumerate(raw)],p).rref()
rref=[list(map(int,row)) for row in T.tolist()]

def pivot(row):return next((i for i,v in enumerate(row) if v),len(row))
piv={C[pivot(row)]:row for row in rref if pivot(row)<len(C)}
basis=[m for m in C if m not in piv]
assert len(basis)==30

def red(d,with_rel=False):
    e=dict(d)
    rows=defaultdict(int)
    for m,f in d.items():
        if m not in piv: continue
        row=piv[m]
        for h,v in zip(C,row):
            if v:e[h]=(e.get(h,0)-f*v)%p
        for h,v in zip(R,row[len(C):]):
            if v:rows[h]=(rows[h]+f*v)%p
    e={m:f for m,f in e.items() if f}
    assert set(e)<=set(basis)
    return (e,{m:x for m,x in rows.items() if x}) if with_rel else e
powers=[one]
for i in range(30):powers.append(red(shift((0,0,1),powers[-1])))
invK=nmod_mat([mv(basis,d) for d in powers[:-1]],p).inv()

def pv(d):return nmod_poly([int(u) for u in (nmod_mat([mv(basis,red(d))],p)*invK).entries()],p)
X=nmod_poly([0,1],p)
M=X**30-pv(powers[-1])
A=list(map(pv,a))
B=list(map(pv,b))

def layer(n):
    return [(u,n,k) for u,d in [('P',9),('Q',16)] for k in range((d-n)%2,d-n+1,2) if (n,k) not in ([(1,0),(9,0)] if u=='P' else [(7,1),(16,0)])]+([('D',n,0)] if n in (3,5,7,9,11) else [])
grid=[k for n in range(16) for k in layer(n) if k!=('Q',0,0)]+[('D',0,1)]
head={('P',0,2*i+1):v for i,v in enumerate(A)}|{('Q',0,2*i+2):v for i,v in enumerate(B)}|{('D',0,1):X**0}

def eqs(n):
    h={}
    for x in grid:
        u,i,k=x
        if i>n or u=='Q':continue
        for y in grid:
            v,j,l=y
            if j+i!=n or v!=('Q' if u=='P' else 'D'):continue
            a=(9-i)*l-(16-j)*k if u=='P' else -2
            if a:h.setdefault(k+l-(u=='P'),[]).append((a,x,y))
    if n in (3,5):
        h[-1]=[(1,('P',n,0),('D',0,1)),(-1,('D',n,0),('P',0,1))]
        if n==5:h[-1].append((-1,('D',3,0),('P',2,1)))
    return dict(sorted(h.items()))
gens=[('Q',1,15),('Q',2,14),('D',3,0)]
H=(0,0,0)

def mm(n):return list(mons(n,(1,2,3)))
z0=X*0
z1=X**0
table={h:{H:v} for h,v in head.items()}|{x:{tuple(int(j==i) for j in range(3)):z1} for i,x in enumerate(gens)}

def inverse(f):
    g,u,v=f.xgcd(M)
    assert g==z1
    return u%M

def rsolve(rows,k):
    r=[list(xs)+[z1*int(i==j) for j in range(len(rows))] for i,xs in enumerate(rows)]
    ids=list(range(len(r)))
    lead=[]
    for j in range(k):
        u=len(lead)
        s=next((i for i in range(u,len(r)) if r[i][j]),None)
        if s==None:continue
        lead.append(j)
        r[u],r[s]=r[s],r[u]
        ids[u],ids[s]=ids[s],ids[u]
        t=inverse(r[u][j])
        r[u]=[(a*t)%M for a in r[u]]
        for i,v in enumerate(r):
            if i==u or not v[j]:continue
            r[i]=[(a-v[j]*b)%M for a,b in zip(v,r[u])]
    return r,lead,ids

def system(n):
    unk=[x for x in layer(n) if x not in gens]
    ms=mm(n) if n<=8 else []
    L=unk+ms
    rows=eqs(n)
    A=[]
    for row in rows.values():
        c=defaultdict(lambda:z0)
        for b,x,y in row:
            if x in unk:c[x]+=b*head[y]
            elif y in unk:c[y]+=b*head[x]
            elif n<=8:
                for t,a in table[x].items():
                    for s,d in table[y].items():c[monsum(t,s)]+=b*a*d
        A.append([c[k]%M for k in L])
    k=len(unk)
    r,lead,ids=rsolve(A,k)
    if len(lead)!=k:print('free',n,[unk[i] for i in range(k) if i not in lead]);raise Exception
    for i,x in enumerate(unk):table[x]={m:-v for m,v in zip(ms,r[i][k:]) if v}
    rr={list(rows)[ids[i]]:r[i][k:len(L)] for i in range(k,len(r)) if any(r[i][k:len(L)])}
    return L,rows,A,r,ids,rr
systems={n:system(n) for n in range(1,16)}

def border(n):
    mons=mm(n)
    rows={}
    for i,sys in systems.items():
        for j,vals in sys[-1].items():
            for t in mm(n-i):
                c={monsum(t,m):v for m,v in zip(mm(i),vals)}
                rows[i,j,t]=[c.get(m,z0) for m in mons]
    return rows,rsolve(list(rows.values()),len(mons))

from pathlib import Path
import re
labels=list(map(int,re.findall(r'\d+',Path('J2/Check/Labels.lean').read_text().split('def labels :')[1].split('def label (')[0])))
assert labels[0]==67

def tag(t):
    u,i,j=t
    if i==0 and j==(2 if u=='Q' else 1):return 1
    return labels[i if u=='D' else (16+i*10+j if u=='P' else 128+i*17+j)]

def weight(t):
    u,i,j=t
    return (j+3*i-(2 if u=='Q' else 1))//2

def seq(l):return '['+','.join(map(str,l))+']'
coord=[t for t in grid if tag(t)!=1]
top=[t for t in coord if t[1]==0]
rest=[t for t in coord if t[1]]

ids=list(map(tag,top))

def num(t):return prod(a**u for a,u in zip(ids[1:4],t))

def term(d):return seq(f'({k},{v})' for k,v in sorted(d.items()) if v%p)

def pol(d):return term({num(m):v for m,v in d.items()})

def comb(l):return seq(f'({i},{m},{u%p})' for i,m,u in l if u%p)

def write(name,body):
    out=Path('J2/NineSixteen')/(name+'.lean')
    out.write_text(body.strip()+'\n\nend J2.NineSixteen\n')

def header(title,imports):
    return ('module\n\n'+''.join('public import J2.'+('NineSixteen.' if '.' not in m else '')+m+'\n' for m in imports.split())+
        '\n/-! # '+title+'\nGenerated by tools/certificates/generate400_nine.py. -/\n\n@[expose] public section\nnoncomputable section\nnamespace J2.NineSixteen\nopen Check\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 16384\n\nvariable {K : Type*} [Field K] [CharP K 107] {σ : ℕ → K}\n\n')


def recurrences(c):
    """Eliminate b1,...,b7 and keep E8,E9,E10 with a1 fixed at c."""
    ns=['Empty','Unit'][c]
    out='namespace '+ns+'\n\n'
    init=term({ids[0]:1,1:-c})
    out+=f'def list0 : List Check.Sum := {init} :: normal 0\n'
    for n in range(1,11):
        val=b[n] if n<=7 else E[n]
        raw={num(m):v for m,v in val.items() if c or wt(m)==n}
        if n<=7:raw[ids[n+3]]=-1
        u=-pow(1+9*n,-1,p) if n<=7 else 1
        co=[(2*n-1,1,u*pow(2,-1,p))]
        if n<=8:
            co.append((n-1,1 if n==1 else ids[n+2],-u*(1+9*n-25)))
        for i in range(1,min(n,5)):
            if n-i<=7:
                co.append((i-1,c if i==1 else ids[i-1],u*(1+9*n-25*i)))
        out+=f'def eq{n} : Check.Sum := {term(raw)}\n'
        out+=f'def list{n} := eq{n} :: list{n-1}\n'
        out+=f'theorem valid{n} : modProof 107 list{n-1} (0,0,eq{n}) {comb([(i,m,v) for i,m,v in co if m])} = true := by\n  decide +kernel\n\n'
    out+=f'theorem base (h : Zeroes σ equations) (ha : value σ {ids[0]} = {c}) : Zeroes σ list10 := by\n'
    out+='  have hi : Zeroes σ (normal 0) := by\n    intro f hf\n    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf\n    rw [(start _).expand,read_rows h (by decide : 0 < 16) _ hr,mul_zero]\n'
    out+='  have h : Zeroes σ list0 := by\n    apply cons_zero hi\n    simp [Check.eval,value_one,ha]\n'
    for n in range(1,11):out+=f'  have h := step h valid{n}\n'
    return out+f'  exact h\n\nend {ns}\n\n'


def initial():
    return header('首层递推与三个消元方程','Reduce')+"""omit [CharP K 107] in
theorem cons_zero {xs : List Check.Sum} {f : Check.Sum} (h : Zeroes σ xs)
    (he : Check.eval σ f = 0) : Zeroes σ (f :: xs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · exact he
  exact h g hg

theorem step {xs : List Check.Sum} {f : Check.Sum} {r : Combo} (h : Zeroes σ xs)
    (hc : modProof 107 xs (0,0,f) r = true) : Zeroes σ (f :: xs) :=
  cons_zero h (h.modProof hc)

"""+recurrences(0).replace('Check.eval,value_one,ha','Check.eval,ha')+recurrences(1)


def emptycase():
    out=header('首层第一系数不能为零','Recurrence')
    out+='namespace Empty\n\n'
    for i,k in enumerate([10,7,5]):
        z=tuple(k if i==j else 0 for j in range(3))
        d,r=red({z:1},True)
        c=comb([(10-n,num(t),-v) for (n,t),v in r.items() if n+wt(t)==wt(z)])
        out+=f'theorem power{i+2} : modPower 107 list10 {ids[i+1]} {k} [[{c}]] = true := by\n  decide +kernel\n\n'
    out+='theorem zero (h : Zeroes σ equations) (ha : value σ 163 = 0) :\n    ∀ i ∈ faceVars, value σ i = 0 := by\n'
    out+='  have hh := base h ha\n'
    for i in range(2,5):out+=f'  have h{i} := hh.modPower power{i}\n'
    out+='  have he := ((hh.erase h2).erase h3).erase h4\n'
    for i,x in enumerate(ids[4:],1):out+=f'  have v{i} : value σ {x} = 0 :=\n    he.modPower (k := 1) (g := [[[(%d,1,1)]]]) (by decide +kernel)\n'%(10-i)
    out+='  intro i hi\n  simp only [faceVars,List.mem_cons,List.not_mem_nil,or_false] at hi\n'
    out+='  rcases hi with '+'|'.join(['rfl']*len(ids))+' <;> assumption\n\nend Empty\n\n'
    out+='''theorem normalize_face (h : Zeroes σ equations)
    (ht : ∃ i ∈ faceVars, value σ i ≠ 0) (hl : ∃ i ∈ laterVars, value σ i ≠ 0) :
    ∃ ρ : ℕ → K, Zeroes ρ equations ∧ value ρ 163 = 1 ∧ ∃ i ∈ laterVars, value ρ i ≠ 0 := by
  have hn : value σ 163 ≠ 0 := by
    intro ha
    obtain ⟨i,hi,hne⟩ := ht
    exact hne (Empty.zero h ha i hi)
  exact h.chart scales (by decide) (by decide +kernel) hn hl
'''
    return out


def bordercase():
    """A smaller basis for the 30-dimensional algebra. Prove only the products with a4."""
    out=header('乘以第四个首层系数的边界关系及三十个幂','First')+'namespace Unit\n\n'
    xs=[]
    def pos(m):return len(xs)-m
    def proof(u,r):
        nonlocal out
        name=str(len(xs)+1)
        prev='db'+str(len(xs)) if xs else 'list10'
        out+='def line'+name+' : Check.Sum := '+pol(u)+'\n'
        out+='def db'+name+' := line'+name+' :: '+prev+'\n'
        out+='theorem line_ok'+name+' : modProof 107 '+prev+' (0,0,line'+name+') '+comb(r)+' = true := by\n  decide +kernel\n\n'
        xs.append(u)
        return len(xs)
    border={}
    for m in basis:
        v=monsum(m,(0,0,1))
        if v in basis:continue
        d,r=red({v:1},True)
        val=summ([{v:1},smul(-1,d)])
        border[m]=proof(val,[(pos(n-10),num(t),k) for (n,t),k in r.items()])
    rels={}
    for i in range(5,31):
        val=summ([{(0,0,i):1},smul(-1,powers[i])])
        c=[(pos(j),1,powers[i-1].get(m,0)) for m,j in border.items()]
        if i-1 in rels:c.append((pos(rels[i-1]),ids[3],1))
        rels[i]=proof(val,c)
    out+='def allRows := db'+str(len(xs))+'\n\n'
    out+='theorem full (h : Zeroes σ equations) (ha : value σ 163 = 1) : Zeroes σ allRows := by\n'
    out+='  have h := base h ha\n'
    for i in range(1,len(xs)+1):out+=f'  have h := step h line_ok{i}\n'
    out+='  exact h\n\n'
    def pvpoly(g):return term({ids[3]**i:int(u) for i,u in enumerate(g)})
    def subs(g):
        return [(pos(j),1,int(g[i])) for i,j in rels.items()]
    out+='def minimal : Check.Sum := '+pvpoly(M)+'\n'
    out+='theorem minimal_ok : modProof 107 allRows (0,0,minimal) '+comb(subs(M))+' = true := by\n  decide +kernel\n\n'
    out+='theorem root (h : Zeroes σ allRows) : Check.eval σ minimal = 0 := h.modProof minimal_ok\n\n'
    book=[]
    combos=[]
    for i,(x,g) in enumerate(zip(ids,A[1:]+B[1:])):
        c=subs(g)
        if i==0:c.append((pos(-10),1,-1))
        if i>=4:c.append((pos(i-3-10),1,1))
        book.append(f'({x},1,{pvpoly(g)})')
        combos.append(comb(c))
    out+='def solved : Book := '+seq(book)+'\n'
    out+='theorem solved_ok : modBatch 107 allRows solved '+seq(combos)+' = true := by\n  decide +kernel\n\n'
    out+='theorem known (h : Zeroes σ allRows) : Holds σ solved := h.modBatch solved_ok\n\nend Unit\n'
    return out


def pack(f,d=8):
    return sum(int(x)<<(d*i) for i,x in enumerate(f))

def codes(table):
    def mon(t):return prod(tag(a)**u for a,u in zip(gens,t))
    return seq(f'({m},{u})' for m,u in sorted((mon(k),pack(g)) for k,g in table.items() if g))

def solutions(D):return seq(f'({tag(t) if t else 0},{codes(v)})' for t,v in D)

def matrix(L):return seq(seq(f'({i},{m},{pack(g)})' for i,m,g in row if g) for row in L)

def ringheader(title,im):
    return header(title,im)+'open Check.Lanes.Multiple\n\n'

def parameter():
    out=ringheader('用首层三十次方程核验后续各行','Powers Check.Lanes.Linear')
    out+='def parameter : Plan := ⟨30,Lanes.Multiple.read 32 '+str(pack(M))+',\n    '+str(pack(-(X**125//M),64))+'⟩\n\n'
    out+='def initial : Packed.Database := '+solutions((t,table[t]) for t in top)+'\n\n'
    out+='''structure State (σ : ℕ → K) : Prop where
  rows : Zeroes σ equations
  root : Packed.Encodes (value σ 193) parameter.modulus 0
  head : Known σ 193 initial

theorem init_state (h : Zeroes σ equations) (ha : value σ 163 = 1) : State σ := by
  have hh := Unit.full h ha
  refine ⟨h,?_,Known.of_book ?_⟩
  · have ht := read_ok σ 193 32 '''+str(pack(M))+'''
    rw [show digits 193 32 '''+str(pack(M))+''' = Unit.minimal by
      decide +kernel,Unit.root hh] at ht
    exact ht
  rw [show book 193 initial = Unit.solved by decide +kernel]
  exact Unit.known hh


def stage (n : ℕ) (db : Packed.Database) : List Lanes.Multiple.Expr :=
  (rows n).map (Lanes.Multiple.row 107 db)

theorem State.layer {n : ℕ} {db next : Packed.Database} {ls : List Mix}
    (h : State σ) (hn : n < 16) (hs : Known σ 193 db)
    (he : tests parameter 107 (stage n db) next ls = true) : Known σ 193 next :=
  (hs.rows (by decide : 0 < 107) (read_rows h.rows hn)).tests h.root
    (by decide) (by decide) he
'''
    return out


def layer_proof(n,prev=''):
    """Verify a left inverse and retain each additional compatibility condition."""
    L,rows,mat,r,ix,rr=systems[n]
    unk=[x for x in layer(n) if x not in gens]
    k=len(unk)
    assert list(rows)==([-1] if n in [3,5] else [])+list(range(n%2,23-n,2))
    sol=[(x,table[x]) for x in unk]
    combos=[[(j,1,z) for j,z in enumerate(v[len(L):])] for v in r[:k]]
    for y,g in rr.items():
        sol.append((None,dict(zip(mm(n),g))))
        u=r[ix.index(list(rows).index(y))]
        combos.append([(j,1,-z) for j,z in enumerate(u[len(L):])])
    if not prev:prev='initial' if n==1 else 'db'+str(n-1)
    out=f'def data{n} : Packed.Database := '+solutions(sol)+'\n'
    out+=f'def db{n} := data{n} ++ {prev}\n'
    out+=f'def witness{n} : List Mix := '+matrix(combos)+'\n\n'
    out+=f'theorem check{n} : tests parameter 107 (stage {n} {prev}) data{n} witness{n} = true := by\n  decide +kernel\n\n'
    if n==1:i='h.head'
    elif n==9:i='(h.blanked hz)'
    elif n>9:i=f'(h.got{n-1} hz)'
    else:i=f'h.got{n-1}'
    arg=' (hz : Small σ)' if n>=9 else ''
    out+=f'theorem State.got{n} (h : State σ){arg} : Known σ 193 db{n} :=\n'
    out+=f'  (h.layer (by decide : {n} < 16) {i} check{n}).append {i}\n\n'
    return out

def levels(lo,hi,dep):
    out=ringheader(f'核验第 {lo} 至 {hi} 层的消元',dep)
    for n in range(lo,hi+1):out+=layer_proof(n,'blank' if n==9 else '')
    return out


def killed():
    """Three rows of a left inverse suffice to kill the parameters."""
    rows,(r,lead,ix)=border(12)
    assert len(lead)==len(mm(12))
    order=[(i,j) for i in [8,7,6] for j in systems[i][-1]]
    powers=[]
    combs=[]
    for i,x in enumerate(gens):
        v=12//(i+1)
        powers.append(f'({tag(x)}^{v},[])')
        u=mm(12).index(tuple(v if i==j else 0 for j in range(3)))
        co=[]
        for ((n,j,t),f) in zip(rows,r[u][len(lead):]):
            co.append((order.index((n,j)),prod(tag(g)**a for g,a in zip(gens,t)),f))
        combs.append(co)
    out=ringheader('四条余式迫使三个参数的幂为零','Middle Check.Lanes.Vanish')
    out+='def powers : Packed.Database := '+seq(powers)+'\n'
    out+='def multipliers : List Mix := '+matrix(combs)+'\n\n'
    out+='''theorem three : tests parameter 107 (Lanes.Multiple.residual db8) powers multipliers = true := by
  decide +kernel


def free : List ℕ := [1063,1187,79]

def Small (σ : ℕ → K) := ∀ i ∈ free, value σ i = 0

theorem State.small (h : State σ) : Small σ := by
  have hz := h.got8.residual.tests h.root (by decide) (by decide) three
  intro i hi
  simp only [free,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact hz.power (n := 12) (by decide)
  · exact hz.power (n := 6) (by decide)
  exact hz.power (n := 4) (by decide)


def blank : Packed.Database :=
  [(1063,[]),(1187,[]),(79,[])] ++ Lanes.Multiple.erase free db8

theorem State.blanked (h : State σ) (hz : Small σ) : Known σ 193 blank := by
  refine Known.append ?_ (h.got8.erase hz)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact (hz 1063 (by decide)).symm
  · exact (hz 1187 (by decide)).symm
  exact (hz 79 (by decide)).symm
'''
    return out


def finish():
    return levels(9,15,'Small')+'''theorem all_clear : laterVars.all (Lanes.Multiple.cleared db15) = true := by
  decide +kernel

theorem State.finish (h : State σ) : ∀ i ∈ laterVars, value σ i = 0 :=
  fun _ hi => (h.got15 h.small).cleared (List.all_eq_true.mp all_clear _ hi)
'''

if __name__=='__main__':
    assert len(border(12)[1][1])==19
    write('Recurrence',initial())
    write('First',emptycase())
    write('Powers',bordercase())
    write('Parameter',parameter())
    write('Early',levels(1,3,'Parameter'))
    write('Middle',levels(4,8,'Early'))
    write('Small',killed())
    write('Late',finish())
