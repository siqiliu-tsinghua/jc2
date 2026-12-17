"""The pure 3:5 corner at 37, computed directly from the bracket rows.

The affine coordinate is f3 after normalizing f1 to one. Homogeneous
elimination cancels f5 only. Every recorded row is a modular polynomial
identity verified by J2.Check.cascade, including the final Krylov change
of basis. No point count or irreducibility assumption is used.
"""
from functools import cache
from heapq import heappush, heappop
from math import prod
from pathlib import Path

import flint

from linear import combine, product, literal, lean_list, prime_labels
from macaulay import monomials
from modular import clean, ModSpan, cascade_cuts, lean_cascade

p = 37
a, b, c, d, e = 2, 3, 5, 7, 11
G = [1,13,17,19,23,29,31,37,41]
K = 43
labels = prime_labels()
out = Path(__file__).resolve().parents[2] / 'J2' / 'TwoTen' / 'Ten'


def code(s, i, j):
    return labels[(s-3)*55+i*11+j]


label = {x:code(3,0,6-i) for i,x in enumerate([a,b,c,d,e],1)}
label.update({x:code(5,0,10-i) for i,x in enumerate(G[1:],1)})
label[K] = labels[200]


@cache
def rename(m):
    if m == 1:
        return 1
    for x,t in label.items():
        if m % x == 0:
            return t*rename(m//x)
    raise ValueError(m)


def poly(q):
    return {rename(t):v for t,v in q.items()}


def plus(*args):
    r = {}
    for k,q in args:
        combine(r,k,q)
    return clean(r,p)


@cache
def key(n):
    E = []
    for t in [a,b,c,d,e]:
        j = 0
        while n%t == 0:
            n //= t
            j += 1
        E.append(j)
    assert n == 1
    return sum((i+1)*j for i,j in enumerate(E)), *E


def no_a(x):
    while x%a == 0:
        x //= a
    return x


def deg(f):
    return max(key(k)[0] for k in f)


def scaled(f,x,t):
    return {k*x:v*t%p for k,v in f.items() if v*t%p}


def input_rows(first):
    f = [1,first,b,c,d,e]
    raw = []
    for k in range(1,14):
        r = {K:-1} if k == 13 else {}
        for i in range(max(0,k-8),min(k,5)+1):
            if f[i]:
                combine(r,8*i-3*k,{f[i]*G[k-i]:1})
        raw.append(clean(r,p))
    return raw


class Script:
    def __init__(self,first):
        self.rows = input_rows(first)
        self.steps = []
        self.seed = []
        self.series = [None]
        V = [1,first,b,c,d,e]
        for k in range(1,13):
            t = pow(3*k,-1,p) if k<=8 else 1
            co = {(k-1,1):t}
            for i in range(max(1,k-8),min(k-1,5)+1):
                if V[i]:
                    co[self.series[k-i],V[i]] = t*(8*i-3*k)%p
            j = self.add(0,co)
            if k <= 8:
                self.series.append(j)
            else:
                self.seed.append(j)

    def add(self,n,co,expected=None):
        row = {}
        for (j,x),t in co.items():
            combine(row,t,scaled(self.rows[j],x,1))
        row = clean(row,p)
        assert all(k%e**n==0 for k in row)
        row = {k//e**n:v for k,v in row.items()}
        if expected is not None:
            assert row == expected,(row,expected)
        k = len(self.rows)
        self.steps.append((n,row,clean(co,p)))
        self.rows.append(row)
        return k

    def saturation(self,trial):
        refs = list(self.seed)
        seen = {}
        for i,(x,co) in enumerate(trial.proofs,4):
            dep = {}
            for (j,m),v in co.items():
                combine(dep,v,{(refs[j],no_a(m)):1})
            row = {no_a(m):v for m,v in trial.rows[i].items()}
            h = tuple(sorted(row.items()))
            if h not in seen:
                seen[h] = self.add(key(x)[-1],dep,row)
            refs.append(seen[h])
        return refs

    def compact(self,targets):
        live = set(targets)
        for i in range(len(self.rows)-1,12,-1):
            if i in live:
                live.update(j for j,_ in self.steps[i-13][2])
        refs = {j:12-j for j in range(13)}
        result = []
        for j,(n,f,co) in enumerate(self.steps,13):
            if j not in live:
                continue
            expr = sorted((refs[i]+len(result),rename(m),t) for (i,m),t in co.items())
            result.append((n,poly(f),expr))
            refs[j] = -len(result)
        assert all(refs[k]+len(result)==i for i,k in enumerate(targets))
        return result


class Homogeneous:
    """Enumerate homogeneous multiples, retaining all weight drops from f5."""

    def __init__(self,base,variables,cap):
        self.vs = variables
        self.cap = cap
        self.rows = list(base)
        self.proofs = []
        self.q = []
        self.piv = {}
        self.prior = lambda m:(key(m)[0],tuple(-j for j in key(m)[1:][::-1]))
        for j in range(len(base)):
            self.put(j,1)
        while self.q:
            _,j,m = heappop(self.q)
            if self.step(scaled(self.rows[j],m,1),{(j,m):1}) == 1:
                break

    def put(self,j,m):
        l = deg(self.rows[j])+key(m)[0]
        if l <= self.cap:
            heappush(self.q,(l,j,m))

    def step(self,f,co):
        while True:
            live = [x for x in f if x in self.piv]
            if not live:
                break
            x = max(live,key=self.prior)
            j = self.piv[x]
            combine(co,-f[x],{(j,1):1})
            combine(f,-f[x],self.rows[j])
            f = clean(f,p)
        if not f:
            return None
        power = min(key(m)[-1] for m in f)
        if power:
            j = len(self.rows)
            self.rows.append({m//e**power:v for m,v in f.items()})
            self.proofs.append((e**power,clean(co,p)))
            self.put(j,1)
            co = {(j,e**power):1}
        m = max(f,key=self.prior)
        t = pow(f[m],-1,p)
        j = len(self.rows)
        self.rows.append(scaled(f,1,t))
        self.proofs.append((1,{k:v*t%p for k,v in co.items() if v%p}))
        self.piv[m] = j
        for u in self.vs:
            self.put(j,u)
        return m


def nonzero():
    s = Script(0)
    T = Homogeneous([s.rows[i] for i in s.seed],[b,c,d,e],21)
    j = s.saturation(T)[T.piv[1]]
    assert s.rows[j]=={1:1}
    return s.compact([j])


def affine():
    t = Script(a)
    T = Homogeneous([t.rows[i] for i in t.seed],[a,b,c,d,e],19)
    s = Script(1)
    refs = s.saturation(T)
    cols = sorted((prod(k**w for k,w in zip([b,c,d,e],E))
                   for i in range(20) for E in monomials(i,(2,3,4,5))),key=key,reverse=True)
    span = ModSpan(p)
    for k,j in T.piv.items():
        if key(k)[0] == 19:
            idx = refs[j]
            assert span.insert(s.rows[idx],{(idx,1):1},cols)
    basis = [m for m in reversed(cols) if m not in span.basis]
    assert len(basis)==29
    # Multiplication by c on the 29 surviving columns.
    matrix = {}
    for k in basis:
        r,co = span.reduce({c*k:1})
        assert not set(r)-set(basis)
        if co:
            h = plus((1,r),(-1,{c*k:1}))
            matrix[k] = (r,s.add(0,co,h))
        else:
            matrix[k] = (r,None)
    powers = []
    vec = {1:1}
    prev = None
    for i in range(30):
        powers.append((vec,prev))
        if i==29:
            break
        h,co = {},{}
        if prev is not None:
            co[prev,c]=1
        for k,v in vec.items():
            r,j=matrix[k]
            combine(h,v,r)
            if j is not None:
                co[j,1]=v
        vec = clean(h,p)
        prev = s.add(0,co,plus((1,vec),(-1,{c**(i+1):1}))) if co else None
    M = flint.nmod_mat([[vec.get(k,0) for k in basis] for vec,_ in powers[:29]],p)
    inv = M.inv()
    result = {}
    for x in [b,d,e,c**29]:
        v = {x:1} if x!=c**29 else powers[29][0]
        A = flint.nmod_mat([[v.get(k,0) for k in basis]],p)*inv
        co = {(powers[29][1],1):1} if x==c**29 else {}
        h = {}
        for i,t in enumerate(A.entries()):
            if not t:
                continue
            h[c**i] = int(t)
            if powers[i][1] is not None:
                co[powers[i][1],1] = -int(t)
        q = plus((1,h),(-1,{x:1}))
        result[x] = s.add(0,co,q)
    proof = s.compact(list(reversed(result.values())))
    return proof,{x:s.rows[j] for x,j in result.items()}


def seq_header(title,imports,split):
    extra = '\nimport J2.Check.CascadeBlocks' if split else ''
    sync = '\nset_option Elab.async false' if split else ''
    return f"""module

{chr(10).join('public import J2.'+name for name in imports.split())}{extra}

/-! # {title}
Generated by tools/certificates/corner210.py. -/

@[expose] public section
namespace J2.TwoTen.Ten.Corner
open Check

set_option maxRecDepth 14000
set_option maxHeartbeats 0{sync}

variable {{K : Type*}} [Field K] [CharP K 37] {{σ : ℕ → K}}
"""


def save(name,body):
    (out/(name+'.lean')).write_text(body+'\nend J2.TwoTen.Ten.Corner\n')


def emit(steps,first,blocks=22):
    cuts = cascade_cuts(input_rows(first), steps, blocks)
    prefix = 'a' if first else 'z'
    init = '[(1,1)]' if first else '[]'
    status = f'(h : Solution σ cornerRows) (ht : value σ (code 3 0 5) = {first})'
    args = f'{status} (hn : value σ (code 3 0 1) ≠ 0)'
    name = 'Shape' if first else 'Missing'
    body=seq_header('The normalized pure corner' if first else 'Exclusion of a vanishing linear term',
                    'TwoTen.Ten.Grid', any(cuts))
    body+=f"""
def {prefix}Start : Book := [(code 3 0 5,1,{init})]
def {prefix}0 := lines cornerRows {prefix}Start {literal([(0,j,1) for j in range(3,16)])}

omit [CharP K 37] in
theorem {prefix}Base {status} : Zeroes σ {prefix}0 := by
  have hb : Holds σ {prefix}Start := by
    intro q hq
    simp only [{prefix}Start,List.mem_singleton] at hq
    subst q
    rw [eval_form]
    simp [ht,Check.eval{',value_one' if first else ''}]
  exact h.rows hb rfl
"""
    for n,i in enumerate(range(0,len(steps),blocks)):
        prev = f'{prefix}Base h ht' if not n else f'{prefix}Proof{n} h ht hn'
        j = n+1
        tag = prefix+str(j)
        body+=f"""
def {tag}Steps : List Step := {lean_list(steps[i:i+blocks])}

def {tag} := prepend {tag}Steps {prefix}{n}

theorem {tag}Ok : cascade 37 (code 3 0 1) {prefix}{n} {tag}Steps = true := by
{lean_cascade(cuts[n])}

theorem {prefix}Proof{j} {args} : Zeroes σ {tag} :=
  ({prev}).cascade hn {tag}Ok
"""
    if not first:
        body+=f"""
theorem first_ne (h : Solution σ cornerRows) (hn : value σ (code 3 0 1) ≠ 0) :
    value σ (code 3 0 5) ≠ 0 := by
  intro ht
  have hz : Zeroes σ [[(1,1)]] := by
    rw [← show {tag}.take 1 = [[(1,1)]] by decide +kernel]
    exact ({prefix}Proof{j} h ht hn).take 1
  exact hz.impossible
"""
    else:
        book = [(label[t],1,{x:y for x,y in steps[-4+k][1].items() if x!=label[t]})
                for k,t in enumerate([b,d,e])]
        body+=f"""
def minimal : Check.Sum := {literal(steps[-1][1])}
def chartBook : Book := {lean_list(book[::-1])}

theorem chart {args} : Check.eval σ minimal = 0 ∧ Holds σ chartBook := by
  have hz : Zeroes σ (minimal :: chartBook.map Check.form) := by
    rw [← show {tag}.take 4 = minimal :: chartBook.map Check.form by decide +kernel]
    exact ({prefix}Proof{j} h ht hn).take 4
  exact ⟨hz _ List.mem_cons_self,fun q hq =>
    hz _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))⟩
"""
    save(name,body)


def normalized():
    steps,raw=affine()
    for k,t in enumerate([b,d,e]):
        steps[-4+k][1][label[t]]=-1
    n,h,co=steps[-1]
    steps[-1]=(n,{m:-t%p for m,t in h.items()},[(i,x,-v%p) for i,x,v in co])
    return steps,raw


if __name__=='__main__':
    emit(nonzero(),0)
    emit(normalized()[0],1)
