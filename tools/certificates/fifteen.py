"""Exact rational elimination in the normalized quartic and quadratic angles.

The only quotient operation used for the witnesses is polynomial congruence.
Lean checks the unreduced integer combinations and their remainders.
"""
from ast import literal_eval
from flint import fmpq_poly as Poly
from linear import expand, clear, form, literal, lean_list, split_extension
from companions import OUT, folder, labels

DEST = OUT.parents[0] / 'TwoForty' / 'Fifteen'
one = Poly([1])


def shape(q):
    src = (OUT / folder(q) / 'Shape.lean').read_text()
    f = literal_eval(src.split('def shape : Book := ')[1].split('\n\n')[0])
    return [(x,d,dict(p)) for x,d,p in f] + [(labels[32+q-1],1,{1:1})]


def key(t,i):
    return labels[16*t+i]


def degrees(q, width=5):
    return [2*q,3*q,q,width+q,width+2*q,2*width,2*width+q,3*width]


def slot(q,t,i,width=5):
    d = degrees(q,width)[t]
    if not 0 <= i <= d or (t in (0,1) and i==0) or (t==4 and i==2*q):
        return 0
    if t<=2 and i==d:
        return 1
    if width == 8 and t >= 5:
        return key(2*t-4,i)
    # At width seven the last two polynomials each occupy two blocks.
    return key(8 if t == 7 and width == 7 else t,i)


def rows(q,t,i,width=5):
    def pair(u,j,v,k,a):
        x,y = slot(q,u,j,width),slot(q,v,k,width)
        return [(x,y,a)] if x*y*a else []

    def row(u,v,m,n,s=0,k=i+2):
        return sum((pair(u,j,v,k-j,m*j+n*(k-j)+s) for j in range(k+1)),[])

    if t==-2:
        x = slot(q,1,i)
        return row(0,2,3,-1,-2,i)+([(x,1,2-5*q)] if x else [])
    if t==-1:
        return row(1,2,2,-1,-2,i)+row(0,0,0,0,2-5*q,i)
    if t==0:
        k = i+2*width+(0 if q==4 else 1)
        return row(0,5,0,0,4,k)+row(3,3,0,0,-1,k)
    if t==1:
        return row(3,1,-3,1)+row(0,4,-2,2)
    if t==2:
        return row(3,4,-2,1)+row(0,6,-1,2)+row(5,1,-3,0)
    if t==3:
        return row(0,7,0,2)+row(3,6,-1,1)+row(5,4,-2,0)
    if t==4:
        return row(3,7,0,1)+row(5,6,-1,0)
    assert t==5
    return pair(3,0,1,1,1)+pair(0,1,4,0,-1)


def variables(q,*ts,width=5):
    return [x for t in ts for i in range(degrees(q,width)[t],-1,-1) if (x:=slot(q,t,i,width))>1]


class Algebra:
    def __init__(self,q,width=5):
        self.q = q
        self.width = width
        self.y = labels[32+q-2]
        self.db = shape(q)
        self.rule = self.group(form(self.db[0]),False)[1]

    def group(self,p,reduce=True):
        d = {}
        for m,a in p.items():
            i = 0
            assert m>0
            while m%self.y==0:
                m //= self.y
                i += 1
            d.setdefault(m,Poly())[i] = int(a)
        return self.reduced(d) if reduce else d

    def ungroup(self,ex):
        return {m*self.y**i:c for m,p in ex.items() for i,c in enumerate(p) if c}

    def reduced(self,d):
        return {k:v for k,g in d.items() if (v:=g%self.rule)}

    def update(self,d,c,p):
        for k,a in p.items():
            x = (d.get(k,Poly()) + c*a)%self.rule
            if x:
                d[k] = x
            else:
                d.pop(k,None)

    def inverse(self,t):
        d,_,a = self.rule.xgcd(t)
        if d!=1:
            return None
        return a % self.rule

    def certificate(self,c):
        return {(j,self.y**i):a for j,g in c.items() for i,a in enumerate(g) if a}

    def echelon(self,polys,xs):
        basis,tail = {},{}
        order = list(xs)
        def reduce(f,c,b):
            for m,(v,w) in b.items():
                if m in f:
                    t = -f[m]
                    self.update(f,t,v)
                    self.update(c,t,w)
        for i,p in enumerate(polys):
            f,c = self.group(p),{i:one}
            reduce(f,c,basis)
            k = next((m for m in order if m in f),None)
            dest = basis
            if k is None:
                reduce(f,c,tail)
                if not f:
                    continue
                k = min(f)
                dest = tail
            a = self.inverse(f[k])
            assert a is not None,(k,f[k])
            dest[k] = self.reduced({m:a*t for m,t in f.items()}), self.reduced({j:a*t for j,t in c.items()})
        out = []
        for x in basis:
            p,c = {x:one},{}
            reduce(p,c,basis)
            assert set(p).isdisjoint(basis)
            out.append((x,p,c))
        for p,c in tail.values():
            out.append((0,p,c))
        return out

    def stage(self,specs,xs,verbose=False):
        coords,ps = [],[]
        for t,i in specs:
            d,p = expand(self.db,rows(self.q,t,i,self.width))
            if p:
                coords.append((t if t>=0 else t+2,i,d))
                ps.append(p)
        out = self.echelon(ps,xs)
        fresh,cs = [],[]
        for x,p,c in out:
            den,r = clear(self.ungroup(p))
            fresh.append((x,den,r))
            k,u = clear({m:a*den for m,a in self.certificate(c).items()})
            cs.append((k,[(j,m,v) for (j,m),v in sorted(u.items())]))
        if verbose:
            known = {x for x,_,_ in fresh if x}
            print('rows',len(ps),'solved',len(known),'free',[labels.index(x) for x in xs if x not in known],
                  'relations',len(out)-len(known),'bytes',len(literal(cs)),len(literal(fresh)))
        self.db = fresh+self.db
        return coords,fresh,cs

    def companion(self):
        q = self.q
        for i in range(1,3*q):
            xs = [slot(q,t,(2+t)*q-i) for t in [0,1]]
            xs = [x for x in xs if x]
            ls = [(-2,3*q-i)]+([(-1,4*q-i)] if i<2*q else [])
            stage = self.stage(ls,xs)
            assert {x for x,_,_ in stage[1]}==set(xs)
            yield stage


def first(q):
    return [(5,0)]+[(1,i) for i in range(24)]


def second(q):
    return [(0,i) for i in range(10)]+[(2,i) for i in range(25)]

def save(q,name,dep,title,body):
    ns = {2:'Tenfold',4:'Eleven'}[q]
    path = DEST / ns
    path.mkdir(exist_ok=True)
    split = q == 4 and name in ('First','Second')
    helper = '\nimport J2.Check.RelationBlocks' if split else ''
    sync = '\nset_option Elab.async false' if split else ''
    (path / (name+'.lean')).write_text(f"""module

public import J2.TwoForty.Fifteen.{dep}{helper}

/-! # {title}

Generated by tools/certificates/fifteen.py. Every integer combination is checked by the kernel.
-/

@[expose] public section
namespace J2.TwoForty.Fifteen.{ns}
open Discriminant Check
set_option maxRecDepth 32768
set_option maxHeartbeats 0{sync}

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
{body}
end J2.TwoForty.Fifteen.{ns}
""")


def base(S,emit=save):
    q = S.q
    x = labels[32+q-1]
    body = f"""
def db0 : Book := Discriminant.{folder(q)}.shape ++ [({x},1,[(1,1)])]

theorem ready0 (h : Data {q} σ) : Holds σ db0 := by
  apply (Discriminant.{folder(q)}.known h.companion h.unit).append
  have he : value σ {x} = 1 := h.unit
  simp [Holds,eval_form,eval,value_one,he]
"""
    n = 0
    for i,(ls,fs,cs) in enumerate(S.companion(),1):
        body += f"""
def step{i} : Book := {lean_list(fs)}
def db{i} := step{i} ++ db{i-1}

theorem ready{i} (h : Data {q} σ) : Holds σ db{i} :=
  h.companion.extend (ready{i-1} h) (n := {n}) (l := {literal(ls)})
    (cs := {lean_list(cs)}) (by decide +kernel)
"""
        n += len(fs)
    emit(q,'Base','Table','The normalized angular rows modulo their parameter relation',body)


def branch(q):
    return {2:'Tenfold',4:'Eleven'}[q]


def chapter(S,step,stage,emit=save):
    q = S.q
    ls,fs,cs = stage
    title,prev = {1:('First','Base'),2:('Second','First'),3:('Third','Second'),4:('Fourth','Third')}[step]
    db = f'db{3*q-1}' if step==1 else f'database{step-1}'
    proof = f'ready{3*q-1}' if step==1 else f'solved{step-1}'
    inputs = S.db[len(fs):]
    rule = next(i for i,t in enumerate(inputs) if t==shape(q)[0])
    witness = ''
    check = "  decide +kernel"
    if q == 4:
        # The certificates reuse dense rows after exact substitution.
        expanded = [expand(inputs,rows(q,x,y)) for x,y,d in ls]
        assert [e for e,p in expanded] == [d for x,y,d in ls]
        width = 2 if step == 1 else 1
        witness,check = split_extension(f'expanded{step}',[p for e,p in expanded],len(fs),3,width)
    src = f"""
def rows{step} : Lines := {lean_list(ls)}
"""
    src += f"""
def part{step}_0 : Book := {lean_list(fs)}

def cert{step}_0 : List Cert := {lean_list(cs)}
{witness}
theorem valid{step}_0 : extension (equations {q}) {db} {rule} rows{step} part{step}_0 cert{step}_0 = true := by
{check}

def database{step} : Book := part{step}_0 ++ ({db})

theorem solved{step} (h : Data {q} σ) : Holds σ database{step} := by
  have hd := {proof} h
  exact h.rows.extend hd valid{step}_0
"""
    emit(q,title,branch(q)+'.'+prev,title+' variation of the spectral table',src)


def one_stage(S):
    q = S.q
    xs = [v for v in variables(q,4,3) if v!=key(3,q+5)]
    if q==2:
        xs.sort(key=lambda m:(m<key(4,0),m))
    stage = S.stage(first(q)[::-1],xs)
    chapter(S,1,stage)



def upper(S):
    stage = S.stage(second(4),variables(4,6,5))
    coords,fs,cs = stage
    residual = [(f,c) for f,c in zip(fs,cs) if not f[0]]
    assert len(residual)==4
    S.db = [f for f,c in residual]+S.db[len(fs):]
    chapter(S,2,(coords,S.db[:4],[c for f,c in residual]))


def final(S,degree):
    # Macaulay multiplication on the three remaining coordinates.
    from itertools import combinations_with_replacement
    from math import prod
    ys = [key(3,j) for j in (9,2,0)]
    ps = [form(a) for a in S.db[:4]]
    terms,indices = [],[]
    for i,p in enumerate(ps):
        for ms in combinations_with_replacement(ys,degree-2):
            terms.append({prod(ms)*k:v for k,v in p.items()})
            indices.append((i,prod(ms)))
    cols = [prod(v) for v in combinations_with_replacement(ys,degree)]
    result = S.echelon(terms,cols)
    target = key(3,9)**degree
    for x,r,w in result:
        if x!=target or r:
            continue
        d,c = clear(S.certificate(w))
        cert = (d,[(indices[i][0],indices[i][1]*m,-a) for (i,m),a in sorted(c.items())])
        k = S.db.index(shape(4)[0])
        save(4,'End','Eleven.Second','The high coefficient of the first variation must vanish',f"""
def witness : Cert := {literal(cert)}

theorem exclude (h : Data 4 σ) : False := by
  have hd := solved2 h
  have hh : Holds σ part2_0 := fun f hf => hd f (List.mem_append_left _ hf)
  have hx := hh.zeros.congruent (hd.reads {k})
    (f := (0,1,[({key(3,9)}^{degree},1)])) (c := witness) (by decide +kernel)
  change eval σ [({key(3,9)}^{degree},1)] = 0 at hx
  rw [eval,eval,Int.cast_one,one_mul,add_zero,value_pow] at hx
  exact h.top (eq_zero_of_pow_eq_zero hx)
""")
        return
    raise ValueError('power not derived')


def lower(S):
    # Keep B_7,...,B_3 and T_6,...,T_2. The weights are one and two.
    xs = sorted(variables(2,6,5),key=lambda m:(m<key(6,0),m))
    second_stage = S.stage(second(2),xs)
    chapter(S,2,second_stage)
    third_stage = S.stage([(3,i) for i in range(24)],variables(2,7))
    chapter(S,3,third_stage)
    ps,ls = [],[]
    for i in range(25):
        d,p = expand(S.db,rows(2,4,i))
        if p:
            ps.append(p)
            ls.append((4,i,d))
    assert all(a for a,_,_ in second_stage[1][:-1]+third_stage[1][:-3])
    extra = [form(f) for f in second_stage[1][-1:]+third_stage[1][-3:]]
    save(2,'Fourth','Tenfold.Third','The twenty-five homogeneous constraints',f"""
def lastRows : Lines := {lean_list(ls)}

def quartics : List Check.Sum := {lean_list(ps)}

def small : List Check.Sum := {lean_list(extra)}

def constraints : List Check.Sum := small ++ quartics

theorem expanded : lines (equations 2) database3 lastRows = quartics := by
  decide +kernel

theorem conditions (h : Data 2 σ) : Zeroes σ constraints := by
  apply Zeroes.append _ (h.rows.rows (solved3 h) expanded)
  have he := (solved3 h).zeros
  have hs : small ⊆ database3.map form := by decide +kernel
  exact fun p hp => he _ (hs hp)
""")
    return extra+ps

if __name__ == '__main__':
    for q in [2,4]:
        s = Algebra(q)
        base(s)
        one_stage(s)
        if q==4:
            upper(s)
            final(s,3)
        else:
            lower(s)
