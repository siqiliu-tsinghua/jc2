"""Weighted coefficient identities for the two signs on the four-six angle.

The drop of the highest coordinate returns to the previously verified
width-six system. On the remaining two charts all multipliers are computed
over F_101, then checked as identities over any field of characteristic 101.
"""
from generate336_single import modular, fixed, rows, save, groups, literal, lean_list
from fifteen import slot
from modular import ideal
from linear import expand, combine, product, split_check
from projective import weight_of
P=101
st,_,vs=modular(2,P,37)
ps=[f for s in st[::-1] for x,_,f in s[1] if not x]
xs=vs[:7]
ys=vs[:6:-1]
weights={x:1 for x in xs}|{x:2 for x in ys}
dbfull=[(x,1,{1:b}) for x,b,_ in fixed(2,P,37)]+[w for s in st for w in s[1]]
def reducep(f):
    return {m:int(c)%P for m,c in f.items() if c%P}


def add(*args):
    q = {}
    for a,f in args:
        combine(q,a,f)
    return reducep(q)


def mul(a,b):
    return reducep(product(a,b))


def cleanof(f,x):
    return {m:a for m,a in f.items() if m%x}


def mon(m):
    out = []
    for x in vs:
        while m%x == 0:
            m //= x
            out.append(x)
    assert m == 1
    return out


def conv(p,db):
    out = {}
    for m,c in p.items():
        part = {1:c}
        for x in mon(m):
            part = mul(part,db.get(x,{x:1}))
        combine(out,1,part)
    return reducep(out)


def solve(p,x):
    assert x in p and all(m==x or m%x for m in p)
    return add((-pow(p[x],-1,P),p),(1,{x:1}))


def delta(i):
    d,p=expand(dbfull,rows(2,0,i-15,width=7))
    return add((pow(d,-1,P),p))
def space(polys, variables=vs):
    eqs = [(weight_of(next(iter(f)),weights),f) if f else (5,{}) for f in polys]
    return ideal(eqs,{x:weights[x] for x in variables},4,P)


def witness(span,f):
    r,c = span.reduce(f)
    assert not r
    return literal(groups([(i,m,int(-v)%P) for (i,m),v in sorted(c.items())]))


n0,n1=delta(14),delta(13)
root=21
top=xs[0]
left=add((1,n0),(-root,{top**2:1}))
right=add((1,n0),(root,{top**2:1}))
def top_rows():
    """Read the eight coefficients just below the leading spectral product.

    Each is verified as a linear combination of constraints and cubic
    constraints times a linear monomial. Only terms down to degree 29
    can contribute, so the unknown constants of T and G are irrelevant.
    """
    def col(t,i):
        a = slot(2,t,i,width=7)
        if a == 0 or (i == 0 and t in (5,7)):
            return {}
        if a in vs or a==1:
            return {a:1}
        d,h = next((d,h) for x,d,h in dbfull if x==a)
        return add((pow(d,-1,P),h))

    def poly(t,n):
        return [col(t,i) for i in range(n+1)]

    def prod(a,b):
        res = [{} for _ in range(len(a)+len(b)-1)]
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                combine(res[i+j],1,mul(u,v))
        return list(map(reducep,res))

    def coeff(a,n):
        return a[n] if 0<=n<len(a) else {}

    def deriv(a):
        return [add((i+1,q)) for i,q in enumerate(a[1:])]

    def plus(*args):
        return [add(*[(k,coeff(f,j)) for k,f in args]) for j in range(max(len(f) for k,f in args))]

    A,D,B,E,T,F = [poly(t,n) for t,n in [(0,4),(1,6),(3,9),(4,11),(5,14),(6,16)]]
    C = prod(B,B)
    N = plus((4,prod(A,T)),(-1,C))
    W = plus((4,prod(prod(A,A),F)),(-4,prod(prod(A,B),E)),(3,prod(D,C)))
    slope = plus((1,prod(A,deriv(N))),(-1,prod(deriv(A),N)))
    base = prod(slope,W)
    # Only J and J*u in the quartic contribute at these degrees.
    J = -A[1][1]*D[1][1]%P
    Ju = add((-D[1][1],B[0]))
    K = prod(C,C)
    H = prod(prod(A,B),C)
    return [add((1,coeff(base,k)),(J,coeff(K,k-1)),(-2,mul(Ju,coeff(H,k))))
            for k in range(36,28,-1)]



from generate288_quadratic import derive
small=derive(lambda *args:None)[1]
t1,t2=ys[:2]
d0={top:{}}
a0=conv(n0,d0)
d1=d0|{t1:solve(a0,t1)}
a1=conv(n1,d1)
ps0=[conv(f,d0) for f in ps]

stem='Single21.Four.At37.'


def write(name,dep,title,body,sub='',*,helper=None):
    if not ' ' in dep:
        dep=stem+dep
    save(2,name,dep,title,body,'At37'+('.'+sub if sub else ''),helper=helper)


def charts():
    sp=space(ps)
    body=f"""
def constraints := residual db4

def weights (i : ℕ) := if i ∈ {literal(xs)} then 1 else 2

theorem homogeneous : graded parameters weights 4 constraints = true := by decide +kernel

def positive : Check.Sum := {literal(left)}
def negative : Check.Sum := {literal(right)}

theorem orientation [CharP K 101] (h : Zeroes σ constraints) :
    eval σ positive = 0 ∨ eval σ negative = 0 := by
  have he := h.chunk (s := Check.mul positive negative)
    (g := {witness(sp,mul(left,right))}) (by decide +kernel)
  rwa [eval_mul,mul_eq_zero] at he
"""
    write('Chart',stem+'Fourth Check.ProjectiveScale',
          'The two square roots of the leading discriminant equation',body)

def lower():
    def system(fs,k=4):
        return ideal([(weight_of(next(iter(f)),weights),f) if f else (5,{}) for f in fs],
                     {x:weights[x] for x in xs[1:]+ys},k,P)
    sp=system([a0]+ps0)
    spans=[None]*3+[system([a0,a1]+ps0,k) for k in (3,4)]
    certs=[]
    for f in small:
        rem,c=spans[weight_of(next(iter(f)),weights)].reduce(reducep(f))
        assert not rem
        certs.append([(i,m,int(-v)%P) for (i,m),v in sorted(c.items())])
    erases=''
    for x in xs[1:]:
        erases+=f'  rw [← eval_remove (hs {x} (by decide))] at ha hb\n'
    body=f"""
variable [CharP K 101]

def short := constraints.map (remove {top})

def first : Check.Sum := {literal(a0)}
def second : Check.Sum := {literal(a1)}

theorem reduced (h : Zeroes σ constraints) (hx : value σ {top} = 0) :
    Zeroes σ (first::second::short) := by
  have hf : eval σ first = 0 := by
    rcases orientation h with hp|hp
    · rw [← eval_remove hx] at hp; exact hp
    · rw [← eval_remove hx] at hp; exact hp
  have ht : Zeroes σ short := h.erase hx
  have hh := (ht.cons hf).chunk (s := Check.mul second second)
    (g := {witness(sp,mul(a1,a1))}) (by decide +kernel)
  rw [eval_mul,mul_self_eq_zero] at hh
  exact (ht.cons hh).cons hf

def witnesses : List Combo := {lean_list(certs)}

open Eighteen.Quadratic in
theorem agrees : modBatch 101 (first::second::short)
    (Eighteen.Quadratic.constraints.map fun f => (0,1,f)) witnesses = true := by
{split_check('modBatch_split',len(certs),2)}

theorem collapsed (h : Zeroes σ constraints) (hx : value σ {top} = 0) :
    ∀ i ∈ parameters, value σ i = 0 := by
  have ht := reduced h hx
  have hc : Zeroes σ Eighteen.Quadratic.constraints := by
    intro f hf
    exact ht.modBatch agrees (0,1,f) (List.mem_map_of_mem hf)
  have hs := Eighteen.Quadratic.trivial hc
  have ha := ht _ List.mem_cons_self
  have hb := ht _ (List.mem_cons_of_mem _ List.mem_cons_self)
{erases}  have hn : (4:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 101]; decide
  have h1 : value σ {t1} = 0 := by
    apply (mul_eq_zero.mp (show (4:K)*value σ {t1} = 0 from ?_)).resolve_left hn
    change eval σ [({t1},4)] = 0 at ha
    simpa [eval] using ha
  have h2 : value σ {t2} = 0 := by
    apply (mul_eq_zero.mp (show (4:K)*value σ {t2} = 0 from ?_)).resolve_left hn
    change eval σ [({t2},4)] = 0 at hb
    simpa [eval] using hb
  have he : parameters ⊆ {top}::{t1}::{t2}::Eighteen.Quadratic.indices := by decide +kernel
  intro i hi
  rcases List.mem_cons.mp (he hi) with rfl|h'
  · exact hx
  rcases List.mem_cons.mp h' with rfl|h'
  · exact h1
  rcases List.mem_cons.mp h' with rfl|h'
  · exact h2
  exact hs _ h'
"""
    write('Closed',stem+'Chart Eighteen.Quadratic.End',
          'When the leading slot is zero the width-six theorem applies',body,helper='ModularBlocks')
def high(mark):
    db={top:{1:1}}
    pivots=[]
    for x,f in zip(ys[:2]+[xs[6]]+ys[2:], [left if mark==1 else right]+top_rows()):
        h=conv(f,db)
        db[x]=solve(h,x)
        pivots.append((x,h[x],db[x]))
    fs=[conv(f,db) for f in ps]
    return db,fs,pivots

ufree=xs[1:6]
uwt={x:i+1 for i,x in enumerate(ufree)}
def deg(f):
    return max([weight_of(m,uwt) for m in f],default=-1)

def leading_products():
    span=space(ps)
    body='\nvariable [CharP K 101]\n'
    for j,f in enumerate(top_rows()):
        body+=f"""
def upper{j} : Check.Sum := {literal(f)}

theorem high{j} (h : Zeroes σ constraints) : eval σ upper{j} = 0 :=
  h.chunk (g := {witness(span,f)}) (by decide +kernel)
"""
    write('High',stem+'Chart Check.Lanes.AssignedPacked',
          'Spectral product from degree thirty-six down to degree twenty-nine',body)


def solve_high(sign, pivots):
    name = 'Plus' if sign==1 else 'Minus'
    hypothesis = 'positive' if sign==1 else 'negative'
    body = f"""
open Check.Lanes
variable [CharP K 101]
namespace {name}

def db0 : Assignments := [({top},[(1,1)])]

omit [CharP K 101] in
theorem start (hx : value σ {top} = 1) : Assigned σ db0 := by
  have h₀ : Assigned σ [] := by simp [Assigned]
  exact h₀.push (by simp [eval,value_one,hx])
"""
    for i,(x,k,rhs) in enumerate(pivots):
        prev = 'start hx' if i==0 else 'done1 hx hr' if i==1 else f'done{i} h hx hr'
        premise = '' if i==0 else ' (h : Zeroes σ constraints)'
        eqn = 'hr' if i==0 else f'(high{i-1} h)'
        body += f"""
def rhs{i+1} : Check.Sum := {literal(rhs)}
def db{i+1} : Assignments := ({x},rhs{i+1})::db{i}

theorem done{i+1}{premise} (hx : value σ {top} = 1) (hr : eval σ {hypothesis} = 0) :
    Assigned σ db{i+1} :=
  ({prev}).solve (x := {xs[1]}) (y := {xs[2]}) (n := 4)
    (by decide : 0 < 101) (by decide) {eqn} (k := {k}) (by decide) (by decide +kernel)
"""
    write(name,'High','Solving nine coordinates on the '+hypothesis+' sheet',
         body+f'\nend {name}\n')


def lane_code(d,x,y):
    group = {}
    for m,a in d.items():
        i = j = 0
        while m%x==0:
            m //= x
            i += 1
        while m%y==0:
            m //= y
            j += 1
        assert i < 40
        row = group.setdefault(m,[])
        if len(row)<=j:
            row.extend([0]*(1+j-len(row)))
        row[j] += (int(a)%P)*256**i
    return sorted(group.items())


from modular import ModSpan
def echelon2(fs,tags):
    def z(m):return (weight_of(m,tags),m)
    span=ModSpan(P)
    for i,f in enumerate(fs):
        q,c=span.reduce(f,{i:1})
        if q:span.insert(q,c,sorted(q,key=z,reverse=True))
    return list(span.basis.values())
def weightedps(sign):
    db,fs,_=high(sign)
    return sorted(echelon2(fs,uwt),key=lambda t:deg(t[0]))

from projective import labels as mons
from flint import nmod_mat
def mac(rows,ds,wt,vs,lim):
    degs=[mons(vs,wt,i) for i in range(lim+1)]
    roots=[(i,m) for t in range(lim+1) for i,d in enumerate(ds) if d<=t for m in degs[t-d]]
    cols={m:t for t,m in enumerate(sum(degs[::-1],[]))}
    mat=nmod_mat(len(cols),len(roots)+1,P)
    for j,(i,m) in enumerate(roots):
        for k,a in rows[i].items():
            mat[cols[k*m],j]=a
    mat[cols[1],len(roots)] = P-1
    piv,n=mat.rref()
    out=[]
    j=0
    for i in range(n):
        while not piv[i,j]:j+=1
        if j>=len(roots):return None
        if piv[i,len(roots)]:out.append((*roots[j],int(piv[i,len(roots)])))
        j+=1
    return out

def unit_code(sign,fs):
    """Clear the lower-weight terms before doing the Macaulay multiplication.
    The sign is reversed twice: packed rows are negatives of the original sums.
    """
    data=weightedps(sign)
    sol=mac([f for f,_ in data],[deg(f) for f,_ in data],uwt,ufree,30)
    assert sol
    cs=[{} for f in fs]
    for i,m,b in sol:
        for j,c in data[i][1].items():
            combine(cs[j],-b*c,{m:1})
    cs=list(map(reducep,cs))
    acc={1:-1}
    for f,c in zip(fs,cs):
        combine(acc,1,mul(f,c))
    assert not reducep(acc)
    return [lane_code(d,xs[2],xs[1]) for d in cs]

def finish(sign):
    db,fs,pivots=high(sign)
    solve_high(sign,pivots)
    name='Plus' if sign==1 else 'Minus'
    hyp='positive' if sign==1 else 'negative'
    x,y=xs[2],xs[1]
    parts=[]
    body=f"""
open Check.Lanes
variable [CharP K 101]
namespace {name}
"""
    for j in range(0,len(fs),4):
        n='block'+str(j//4)
        parts.append(n)
        codes=[lane_code(add((-1,f)),x,y) for f in fs[j:j+4]]
        body+=f"""
def {n} : List Codes := {lean_list(codes)}

theorem {n}_zero (h : Zeroes σ constraints) (ht : Assigned σ db9) :
    ∀ f ∈ {n}, Means σ (value σ {x}) (value σ {y}) (loadBase 256 f) 0 :=
  ht.compressed (n := 4) (by decide : 0 < 101) (by decide)
    (fs := constraints.drop {j}) (fun f hf => h f (List.mem_of_mem_drop hf)) (by decide +kernel)
"""
    steps='\n'.join(f'  · exact {n}_zero h ht f h{i}' for i,n in enumerate(parts))
    body+=f"""
def vectors : List Codes := {' ++ '.join(parts)}

theorem sums (h : Zeroes σ constraints) (ht : Assigned σ db9) :
    ∀ f ∈ vectors, Means σ (value σ {x}) (value σ {y}) (loadBase 256 f) 0 := by
  intro f hf
  simp only [vectors,List.mem_append,or_assoc] at hf
  rcases hf with {'|'.join(f'h{i}' for i in range(len(parts)))}
{steps}

end {name}
"""
    write(name+'Blocks',name,'Compressed rows in the five remaining variables',body)
    body=f"""
open Check.Lanes
variable [CharP K 101]
namespace {name}

def multipliers : List Codes := {lean_list(unit_code(sign,fs))}

theorem identity : bezout 101 (vectors.map (loadBase 256)) multipliers = true := by
  decide +kernel

theorem exclude (h : Zeroes σ constraints) (hx : value σ {top} = 1)
    (hr : eval σ {hyp} = 0) : False :=
  compressed_false (by decide : 101 ≤ 256) (sums h (done9 h hx hr)) identity

end {name}
"""
    write(name+'End',name+'Blocks','Unit from the five-variable coefficient rows',body)


def finish_chart():
    write('Power',stem+'Closed '+stem+'PlusEnd '+stem+'MinusEnd',
          'All fifteen positive-weight coordinates are zero',f"""
theorem excluded [CharP K 101] (ht : Solution σ trial) (hd : Holds σ db0)
    (hi : ∃ i ∈ active, value σ i ≠ 0) : False := by
  apply impossible ht hd hi
  intro h
  by_cases hx : value σ {top} = 0
  · exact collapsed h hx
  obtain ⟨τ,hτ,he⟩ := h.normalize homogeneous (by decide) (by decide) hx
  exfalso
  rcases orientation hτ with hp|hm
  · exact Plus.exclude hτ he hp
  exact Minus.exclude hτ he hm
""")
    from generate336_single import close
    close(2)

if __name__ == '__main__':
    charts()
    lower()
    leading_products()
    for sign in [1,-1]:
        finish(sign)
    finish_chart()
