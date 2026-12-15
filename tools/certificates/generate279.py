"""Reconstruct the degree 279 clocks over F_37, §3.42.

These witnesses are checked over arbitrary extensions by the Lean kernel.
"""
from math import comb
from pathlib import Path
from time import monotonic

from flint import nmod_mat
from linear import combine, lean_list, literal
from projective import labels, weight_of

P = 37
OUT = Path(__file__).resolve().parents[2] / "J2/EightLight"

# Label the homogenizer and five interior coefficients of the auxiliary.
vs = [2, 3, 5, 7, 11, 13]
weights = dict(zip(vs, [1, 1, 2, 3, 2, 1]))
aux = [17, 19, 23, 29, 31, 41, 43]


def reduce_p(f):
    return {m: c % P for m,c in f.items() if c % P}


def clock(z):
    g = [1, *vs[1:], 1]
    m = [1, *aux, 1]
    for k in range(1, 14):
        # The two middle exponents add to 13 in the derivative,
        # so their product disappears before homogenization.
        w = 5 if k == 7 else min(k, 14-k)
        f = {2**w: -13*(-1)**k*comb(14, k)}
        for i in range(max(0, k-6), min(8,k)+1):
            j = k-i
            c = (13-i-3*j)*(z if i == 8 else 1)*(-pow(z,-1,P) if j == 6 else 1)
            if not c:
                continue
            n = w-min(i, 8-i)-min(j, 6-j)
            assert n >= 0
            combine(f, c, {m[i]*g[j]*2**n: 1})
        yield reduce_p(f)


def middle(z):
    rows = list(clock(z))
    for k in range(4,10):
        f = rows[k].copy()
        c = [(k,1,1)]
        for j in [3,2,10,1,11,0,12]:
            x = aux[j if j<=3 else j-6]
            a = pow(rows[j][x],-1,P)
            for t,b in list(f.items()):
                if t % x:
                    continue
                e = -a*b % P
                combine(f,e,{u*(t//x):r for u,r in rows[j].items()})
                if e:
                    c.append((j,t//x,e))
        f = reduce_p(f)
        assert all(all(t % x for x in aux) for t in f)
        yield f,c


def solve(fs, ws, n, target):
    """Use the sparsest equations as pivots, retaining a triangular proof."""
    start = monotonic()
    def report(*msg):
        print(round(monotonic()-start, 2), *msg, flush=True)
    idx = list(ws)
    ms = labels(idx, ws, n)
    base = {m:i for i,m in enumerate(ms)}
    specs = []
    forms = []
    for j,f in sorted(enumerate(fs),key=lambda t:len(t[1])):
        if not f:
            continue
        d = weight_of(next(iter(f)),ws)
        assert all(weight_of(m,ws)==d for m in f)
        for t in labels(idx,ws,n-d):
            specs.append((j,t))
            forms.append({base[t*m]:a for m,a in f.items()})
    report(len(ms),len(specs))
    import heapq
    # A column is an available multiple of a clock equation. Use low-fill
    # pivots, then solve the dense core over the prime field.
    rows = [set() for _ in ms]
    for j,f in enumerate(forms):
        for i in f:
            rows[i].add(j)
    avail = [(len(r),i) for i,r in enumerate(rows)]
    heapq.heapify(avail)
    b = {base[target]:P-1}
    steps = []
    mult = 0
    while avail:
        size,i = heapq.heappop(avail)
        if not rows[i] or len(rows[i])!=size:
            continue
        j = min(rows[i],key=lambda c:len(forms[c]))
        f = forms[j]
        if size*len(f)>3000:
            break
        inv = pow(f[i],-1,P)
        steps.append((j,inv*b.get(i,0),[(k,-inv*forms[k][i]) for k in rows[i] if k!=j]))
        mult += len(f)*len(rows[i])
        if i in b:
            combine(b,-b[i]*inv,f)
            b = reduce_p(b)
        for k in list(rows[i]):
            if k==j:
                continue
            g = forms[k]
            a = -inv*g[i] % P
            for t,h in f.items():
                e = (g.get(t,0)+a*h) % P
                if e:
                    if t not in g:
                        rows[t].add(k)
                    g[t] = e
                elif t in g:
                    del g[t]
                    rows[t].remove(k)
        for t in f:
            rows[t].remove(j)
            if rows[t]:
                heapq.heappush(avail,(len(rows[t]),t))
        forms[j] = {}
    rem = {i:l for l,i in enumerate(i for i,r in enumerate(rows) if r)}
    cols = [j for j,f in enumerate(forms) if f]
    report(len(steps),mult,len(rem),len(cols))
    if any(i not in rem for i in b):
        return None
    c = {}
    if b:
        a = nmod_mat(len(rem),len(cols)+1,P)
        for k,j in enumerate(cols):
            for i,h in forms[j].items():
                a[rem[i],k] = h
        for i,h in b.items():
            a[rem[i],len(cols)] = h
        mat,rk = a.rref()
        k = 0
        for i in range(rk):
            while not mat[i,k]:
                k += 1
            if k==len(cols):
                return None
            c[cols[k]] = int(mat[i,len(cols)])
        report('rank',rk)
    for j,t,q in reversed(steps):
        c[j] = (t+sum(h*c.get(k,0) for k,h in q)) % P
    proof = [{} for _ in fs]
    check = {target:1}
    for j,a in c.items():
        if a:
            i,t = specs[j]
            proof[i][t]=a
            combine(check,a,{t*m:v for m,v in fs[i].items()})
    assert not reduce_p(check)
    report('ok',[len(r) for r in proof])
    return proof

def encode(f, x=3, y=13):
    cells = {}
    for m,a in f.items():
        i,j = 0,0
        while m%x==0:
            m //= x
            i += 1
        while m%y==0:
            m //= y
            j += 1
        g = cells.setdefault(m, [])
        g.extend([0]*(j+1-len(g)))
        g[j] += a << (6*i)
    return sorted(cells.items())



# The two quartics differ by a multiple of X^2.  After completing
# the square the middle coefficient of M is an independent variable.
sq_labels = [2,3,5,7,11,13]
sq_ws = dict(zip(sq_labels,[1,1,2,3,4,4]))
sq_g = [17,19,23,29,31,41]


def square_clock():
    a,b,c,d,e = sq_labels[1:]
    m = [{1:1},{a:2},{a*a:1,b:2},{a*b:2,c:2},{e:1},
         {a*d:2,b*c:2},{c*c:1,b*d:2},{c*d:2},{d*d:1}]
    g = [1,*sq_g]
    for k in range(1,15):
        f = {2**k:-13*(-1)**k*comb(14,k)}
        for i in range(max(k-6,0),min(8,k)+1):
            j = k-i
            combine(f,13-i-3*j,{t*g[j]:a for t,a in m[i].items()})
        yield f


def residual():
    ps = list(square_clock())
    for k in range(6,14):
        f = ps[k].copy()
        c = [(k,1,1)]
        for j in reversed(range(6)):
            x = sq_g[j]
            a = pow(ps[j][x],-1,P)
            for t,b in list(f.items()):
                if t % x:
                    continue
                e = -a*b % P
                combine(f,e,{u*(t//x):r for u,r in ps[j].items()})
                if e:
                    c.append((j,t//x,e))
        yield reduce_p(f),c


def certify(source, title, ns, equations, env, ps, shifted, ws, others, pivots, degree, y, body):
    from projective import groups, power_combo
    fs,cs = zip(*shifted)
    proof = solve(fs,ws,degree,2**degree)
    head = f"""module

public import J2.EightLight.{source}

/-! # {title}

Generated by tools/certificates/generate279.py. -/

@[expose] public section
namespace J2.EightLight.{ns}
open Check

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

def rows : List Check.Sum := {lean_list(fs)}

theorem middle {{K : Type*}} [Field K] [CharP K 37] {{σ : ℕ → K}}
    (v : Zeroes σ {equations}) : Zeroes σ rows := by
  unfold rows
"""
    for c in cs:
        head += f"  apply Zeroes.cons _ (v.chunk (g := {literal(groups(c))}) (by decide +kernel))\n"
    head += '  exact empty σ\n'
    for i,f in enumerate(proof):
        head += f"\ndef coeff{i} : Lanes.Codes := {lean_list(encode(f,3,y))}\n"
    head += f"""
def witness := [{','.join('coeff'+str(i) for i in range(len(proof)))}]

theorem power : Lanes.provePower 37 3 {y} rows 2 {degree} witness = true := by decide +kernel

def rows0 := rows.map (remove 2)
"""
    live = list(ws)[1:]
    def erase(fs,x):
        return [{m:a for m,a in f.items() if m%x} for f in fs]
    fs = erase(fs,2)
    for i in range(5):
        for n in range(1,degree+1):
            ans = power_combo(fs,live,ws,P,n)
            if ans:
                break
        _,_,x,c = ans
        live.remove(x)
        fs = erase(fs,x)
        head += f"""
def cert{i} : Groups := {lean_list(groups(c))}

theorem power{i} : modPower 37 rows{i} {x} {n//ws[x]} cert{i} = true := by decide +kernel
"""
        body += f"  have h{x} := v{i}.modPower power{i}\n"
        if live:
            head += f"\ndef rows{i+1} := rows{i}.map (remove {x})\n"
            body += f"  have v{i+1} := v{i}.erase h{x}\n"
    last = equations
    for x in ws:
        last = f"({last}.map (remove {x}))"
    head += f"\ndef endRows := {last}\n"
    body += "  have ht : Zeroes " + env + " endRows := " + '('*(len(ws)-1) + 'v'
    for k,x in enumerate(ws):
        body += f".erase h{x}" + (')' if k < len(ws)-1 else '\n')
    for x,idx in zip(others,pivots):
        a = -pow(ps[idx][x],-1,P)%P
        body += f"  have h{x} := ht.modPower (x := {x}) (k := 1) (g := [[[({idx},1,{a})]]]) (by decide +kernel)\n"
    return head,body


def phase(z):
    u = pow(z,-1,P)
    body = f"""
theorem exclude {{K : Type*}} [Field K] [CharP K 37] {{p : Fin 13 → K}}
    (v : Zeroes (assignment p) (input {z} {u})) : ∀ k, p k = 0 := by
  have h := middle v
  have h2 := Lanes.power_zero h (by decide : 0 < 37) (by decide) power
  have v0 : Zeroes (assignment p) rows0 := h.erase h2
"""
    head,body = certify("Input", f"Endpoint phase {z} of the two-point clock modulo 37",
                       f"Phase{z}", f"(input {z} {u})", "(assignment p)", list(clock(z)),
                       middle(z), weights, aux, [0,1,2,3,10,11,12], 22, 13, body)
    body += '  exact all_zero ' + ' '.join(f'h{x}' for x in [2]+aux+vs[1:]) + '\n'
    tail = f"\nend J2.EightLight.Phase{z}\n"
    (OUT / f"Phase{z}.lean").write_text(head+body+tail)



def square():
    body = """
theorem exclude {K : Type*} [Field K] [CharP K 37] {σ : ℕ → K}
    (v : Zeroes σ clock) : ∀ i ∈ slots, value σ i = 0 := by
  have h := middle v
  have h2 := Lanes.power_zero h (by decide : 0 < 37) (by decide) power
  have v0 : Zeroes σ rows0 := h.erase h2
"""
    head,body = certify("SquareInput", "No nontrivial quartic product modulo 37",
                       "Quartic", "clock", "σ", list(square_clock()), residual(),
                       sq_ws, sq_g, range(6), 26, 5, body)
    body += '  intro i hi\n  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi\n'
    body += '  rcases hi with ' + '|'.join(['rfl']*12) + '\n'
    body += ''.join('  · exact h'+str(x)+'\n' for x in sq_labels+sq_g)
    tail = "\nend J2.EightLight.Quartic\n"
    (OUT / "SquareCert.lean").write_text(head+body+tail)


if __name__ == "__main__":
    for z in [6,10,11]:
        phase(z)
    square()
