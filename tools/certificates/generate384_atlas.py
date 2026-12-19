"""Kernel certificates for the angular equations of path 25 at 384.

The row reductions only propose polynomial combinations. Each equation
in a new batch is checked against earlier ones over the indicated field,
including the possible factors y and b cancelled in that step.
"""
import sys
from pathlib import Path
from itertools import groupby
from math import prod
from flint import nmod_mpoly_ctx, nmod_mat, nmod_poly

ROOT = Path(__file__).resolve().parents[2]
# The degree-six chart has two zero slopes and three remaining parameters.
SHORT = '--seventeen' in sys.argv
WIDTH = 43 if SHORT else 133
NS = 'J2.ThreeEightyFour.Atlas.'+('Seventeen' if SHORT else 'Twenty')
OUT = ROOT.joinpath(*NS.split('.'))
O = (0,0,0,0)
K = (1,0,0,0)
Y = (0,0,1,0)
B = (0,0,0,1)


def rows(p):
    """The four nonconstant coefficients of the folded equation."""
    ctx = nmod_mpoly_ctx.get(('k','u','y','b','x'),p)
    k,u,y,b,X = ctx.gens()
    w0 = 1+8*k*k
    c0 = 20+24*k+64*k**3
    r0 = k-u*w0
    t = w0-u*c0
    d = 1+8*u*u*w0-16*u*k
    r = t+81*pow(4,-1,p)*y
    if SHORT:
        b,r = 0*k,0*k
    c = c0+b*X
    g = u+X
    e = (1-k)*y+X
    R = r0+r*X
    w = g*c+t
    S = (w*(8*d*e**2+8*e*y*(R-t*g)-y*y*(t+216*g**2))+c*(d*e*y+R*y*y)
         -64*e**2*R**2-16*e*R*t*y-y*y*(432*g*R+27*d))
    data = [{(i,j,l-(x==1),a):int(v) for (i,j,l,a,h),v in S.to_dict().items()
             if h==x} for x in range(1,5)]
    if SHORT:
        # The third coefficient has a separate nonvanishing factor c0.
        g = 8*d-8*y*t-216*y*y
        return data[:2]+[{m[:4]:int(v) for m,v in g.to_dict().items()}]
    return data


def plus(m,n):
    return tuple(i+j for i,j in zip(m,n))


def sub(m,n):
    return tuple(i-j for i,j in zip(m,n))


def wt(m):
    return sum(m)+m[3]*2


def order(m):
    return (wt(m),-m[2],m[3],m[1],m[0])


def times(f,a):
    return {plus(m,a):v for m,v in f.items()}


def shifts(d,l):
    for b in range(1 if SHORT else l+1):
        for k in range(d-b*3+1):
            for u in range(d-b*3-k+1):
                for y in range(d-b*3-k-u+1):
                    yield k,u,y,b


def reduce_rows(p,fs,cap,finish=False):
    """Select independent input rows, preferring constant multipliers."""
    items = [(i,m) for i,f in enumerate(fs)
             for m in shifts(cap-max(map(wt,f)),2-max(j[3] for j in f))]
    items.sort(key=lambda x:(wt(x[1]),-x[0]))
    mult = [times(fs[i],m) for i,m in items]
    dom = sorted({m for f in mult for m in f},key=order,reverse=True)
    idx = {m:i for i,m in enumerate(dom)}
    N = len(dom)
    R = nmod_mat(N,len(mult),p)
    for i,f in enumerate(mult):
        for m,c in f.items():
            R[idx[m],i] = c
    R,r = R.rref()
    sel = []
    z = 0
    for j in range(r):
        while not R[j,z]:
            z += 1
        sel.append(z)
    items = [items[i] for i in sel]
    mat = nmod_mat(r,N+r,p)
    for i,h in enumerate(sel):
        for m,c in mult[h].items():
            mat[i,idx[m]] = c
        mat[i,N+i] = 1
    mat,n = mat.rref()
    lead = {}
    j = 0
    for i in range(n):
        while j<N and not mat[i,j]:
            j += 1
        assert j<N
        lead[j] = i
    rest = [(j,m) for j,m in enumerate(dom) if j not in lead]

    def reduced(j,divide=True):
        i = lead[j]
        f = {dom[j]:1}
        f.update({m:int(mat[i,t]) for t,m in rest if t>j and mat[i,t]})
        g = (0,0,min(m[2] for m in f),min(m[3] for m in f)) if divide else O
        x = {pair:int(mat[i,N+h]) for h,pair in enumerate(items) if mat[i,N+h]}
        return times(f,sub(O,g)),g,x

    if finish:
        base = [m for _,m in rest]
        border = [plus(m,K) for m in base if plus(m,K) not in base]
        return base,[reduced(idx[m],False) for m in border]

    # Small leading terms, with optional cancellation of y and b.
    mask,got = [],[]
    prev = [max(f,key=order) for f in fs]
    for j in reversed(lead):
        if any(min(sub(dom[j],b))>=0 for b in prev+mask):
            continue
        eq = reduced(j)
        mask.append(sub(dom[j],eq[1]))
        got.append(eq)
    for j,i in reversed(lead.items()):
        a = dom[j]
        if not any(a[z] and all(m[z] or t<=j or not mat[i,t] for t,m in rest) for z in (2,3)):
            continue
        eq = reduced(j)
        q = sub(a,eq[1])
        if any(min(sub(q,b))>=0 for b in mask):
            continue
        mask.append(q)
        got.append(eq)
    return got


def stages(p):
    fs = rows(p)
    for cap in [13]*2+[12]*3+[11]*3+[10]*14:
        gs = reduce_rows(p,fs,cap) or reduce_rows(p,fs,cap+1)
        if not gs:
            break
        gs.sort(key=lambda g:(wt(next(iter(g[0]))),len(g[0])))
        gs = sorted(gs[:8],key=lambda g:g[1])
        yield fs,gs
        fs = fs+[v for v,g,x in gs]
    base,border = reduce_rows(p,fs,10,True)
    assert len(base)==WIDTH-1
    yield fs,border


def data(f):
    if not f:
        return '0'
    if len(f)==1 and O in f:
        return str(f[O])
    a = {}
    for (i,j,k,l),c in f.items():
        assert 0<=i<128 and 0<=j<256 and 0<=k<256 and l>=0 and 0<c<64
        m = j+256*k+65536*l
        a[m] = a.get(m,0)+(c<<(6*i))
    return '.code ['+','.join('(%d,%d)'%t for t in sorted(a.items()))+']'


def row(fs,f,g,x):
    gs = [{} for _ in fs]
    for (j,m),v in x.items():
        gs[j][m] = v
    return '('+data(f)+',['+','.join(data(h) for h in gs)+'])'


def shape(fs,rs):
    maxs = [0]*4
    def track(f,v=O):
        for i in range(4):
            maxs[i] = max(maxs[i],max(m[i] for m in f)+v[i])
    for f in fs:
        track(f)
    for f,g,x in rs:
        track(f,g)
        for (j,m) in x:
            track(fs[j],m)
    return tuple(v+1 for v in maxs[:3]),prod(v+1 for v in maxs)


def save(name,dep,title,body):
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/(name+'.lean')).write_text(f"""module

public import {dep}

/-! # {title}

Generated by tools/certificates/generate384_atlas.py{" --seventeen" if SHORT else ""}.
-/

@[expose] public section
namespace {NS}
open Check.Box
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
variable {{K : Type*}} [Field K] [CharP K 43] {{e : Env K}}

{body.strip()}

end {NS}
""")


def angular():
    p = 43
    steps = list(stages(p))
    src = 'def db0 : List Form := [\n  '+',\n  '.join(data(f) for f in steps[0][0])+']\n'
    save('Input','J2.Check.BoxBatch',('Three' if SHORT else 'Four')+' equations at the common origin',src)
    dep = NS+'.Input'
    for j,(fs,gs) in enumerate(steps):
        last = j==len(steps)-1
        cs = []
        for g,group in groupby(gs,lambda t:t[1]):
            l = list(group)
            for i in range(0,len(l),4):
                cs.append((g,l[i:i+4]))
        label = 'Border' if last else f'Step{j+1}'
        out = 'border' if last else f'db{j+1}'
        src = ''
        proof = ''
        blocks = []
        for h,(g,l) in enumerate(cs):
            name = 'line%d_%d'%(j,h)
            a = {O:'1',Y:'.third',B:'.fourth'}[g]
            b = {O:'(by rw [Form.eval_ofNat,Nat.cast_one]; exact one_ne_zero)',Y:'hy',B:'hb'}[g]
            s,n = shape(fs,l)
            src += 'def '+name+' : Rows := [\n  '+',\n  '.join(row(fs,*z) for z in l)+']\n\n'
            src += f"""theorem {name}_ok : batch {s} 43 {n} db{j} {a} {name} = true := by
  decide +kernel

"""
            proof += f"  have z{h} := hz.infer_batch (by decide) (by decide) (d := {a}) {b} {name}_ok\n"
            blocks.append(name+'.map Prod.fst')
        cum = ([] if last else ['db'+str(j)])+blocks
        ids = ([] if last else ['hz'])+['z'+str(i) for i in range(len(cs))]
        term = ids[0]
        for v in ids[1:]:
            term = f'({term}.append {v})'
        src += 'def '+out+' : List Form := '+ ' ++\n  '.join(cum)+'\n\n'
        src += f"""theorem {out}_zero (hy : e.z ≠ 0) (hb : e.t ≠ 0) (h : Zeroes e db0) :
    Zeroes e {out} := by
"""
        proof = ('  have hz := h\n' if j==0 else f'  have hz := db{j}_zero hy hb h\n')+proof
        if j==0:
            if 'hb' not in proof:
                src = src.replace('(hb :', '(_hb :')
        if SHORT:
            src = src.replace(' (hb : e.t ≠ 0)','').replace(' (_hb : e.t ≠ 0)','')
            proof = proof.replace(' hy hb h',' hy h')
            if 'hy' not in proof:
                src = src.replace('(hy :','(_hy :')
        src += proof+'  exact '+term+'\n'
        save(label,dep,'Multiplication by the first coordinate' if last else
             f'Angular reduction, step {j+1}',src)
        dep = NS+'.'+label
    return steps[-1]


def digits(a):
    return sum(int(x)<<(6*i) for i,x in enumerate(a))


def power_table(p,fs,border):
    """Express powers through small representatives and read back the parameters."""
    base,_ = reduce_rows(p,fs,10,True)
    index = {m:i for i,m in enumerate(base)}
    r = len(base)
    T = nmod_mat(r,r,p)
    rel = [f for f,g,x in border]
    g = {next(iter(f)):i for i,f in enumerate(rel)}
    h = {O:1}
    trace = []
    for i in range(r):
        for m,c in h.items():
            T[i,index[m]] = c
        f = times(h,K)
        used = {}
        for m,c in list(f.items()):
            if m not in g:
                continue
            j = g[m]
            used[j,O] = c
            for t,v in rel[j].items():
                f[t] = (f.get(t,0)-v*c)%p
        h = {m:c for m,c in f.items() if c}
        trace.append((h,O,used))
    R = T.inv()
    v = nmod_mat(1,r,p)
    for m,c in h.items():
        v[0,index[m]] = c
    a = [(-int(x))%p for x in (v*R).entries()]+[1]
    codes = [digits(a)]
    params = [(0,1,0,0),Y]+([] if SHORT else [B])
    for m in params:
        codes.append(digits([R[index[m],i] for i in range(r)]))
    return rel,trace,codes


def powers(fs,gs):
    rel,trace,codes = power_table(43,fs,gs)
    shape1,n = shape(rel,trace)
    # Include the extra first-coordinate factor of every power.
    s = (shape1[0]+1,*shape1[1:])
    n = n//shape1[0]*s[0]
    dep = NS+'.Border\npublic import J2.Check.BoxSpan'
    groups,chunk = (2,7) if SHORT else (4,11)
    for j in range(groups):
        src = ''
        for h in range(3*j,3*(j+1)):
            l = trace[chunk*h:chunk*(h+1)]
            src += f'def part{h} : Rows := [\n  '+',\n  '.join(row(rel,*z) for z in l)+']\n\n'
            total = f'table{h-1} ++ part{h}' if h else 'part0'
            proof = f'  apply walk_append walk{h-1}\n' if h else ''
            src += f"""def table{h} : Rows := {total}

theorem walk{h} : walk {s} 43 {n} border 1 table{h} = true := by
{proof}  decide +kernel

"""
        save('Span'+str(j),dep,'Power table through exponent '+str((j+1)*3*chunk),src)
        dep = NS+'.Span'+str(j)

    src = """def representatives : List Form := 1 :: table11.map Prod.fst

theorem coordinates (hy : e.z ≠ 0) (hb : e.t ≠ 0) (h : Zeroes e db0) :
    Powers e 1 representatives := by
  have hh := (border_zero hy hb h).powers (by decide) (by decide) walk11
  rw [Form.eval_ofNat,Nat.cast_one] at hh
  exact hh

"""
    if SHORT:
        src = src.replace(' (hb : e.t ≠ 0)','').replace(' hy hb h',' hy h')
        src = src.replace('table11','table5').replace('walk11','walk5')
    for name,f,code,target in zip(('equation','second','ratio','slope'),('0','.snd','.third','.fourth'),
                                   codes,('0','e.y','e.z','e.t')):
        done = '(Form.eval_ofNat e 0).trans Nat.cast_zero' if f=='0' else 'rfl'
        src += f"""def {name} : Form := Form.series {WIDTH} {code}

theorem {name}_check :
    Form.test {s} 43 {n} (Form.project representatives {code}-{f}) = true := by
  decide +kernel

theorem {name}_eval (h : Powers e 1 representatives) :
    Form.eval e {name} = {target} := by
  refine (Form.readback h (by decide) (by decide) {name}_check).trans ?_
  exact {done}

"""
    save('Coordinates',dep,('A single parameter for the three angular coefficients' if SHORT else
                            'A single parameter for the four angular coefficients'),src)
    return codes


if __name__=='__main__':
    powers(*angular())
