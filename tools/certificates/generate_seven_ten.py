"""Polynomial certificates for the 5:7 terminal angle of multiplicity ten.

Run from the repository root with python-flint and a compiled panel.cpp:
    python3 tools/certificates/generate_seven_ten.py ./panel

The panel solver is only a search tool. All identities, including the jet
and variation formulae, are checked over the prime field by Lean.
"""
from functools import cache
from io import StringIO
from math import prod
from pathlib import Path
import subprocess
import sys
import flint

P = 73
R = flint.nmod_mpoly_ctx.get(tuple("abcdef"), P)
weights = (2, 3, 4, 5, 6, 7)


def expansions(t):
    f = [R.constant(1), R.constant(5*t), *R.gens()]

    def jet(b, n):
        a = [f[0]]
        for i in range(1, n+1):
            s = sum(((5+b)*j-5*i)*f[j]*a[i-j] for j in range(1, min(i, 7)+1))
            a.append(pow(5*i, -1, P)*s)
        return a

    g = jet(7, 16)
    k = jet(1, 19)
    k2 = jet(2, 4)
    e = jet(11, 35)
    f2 = jet(10, 14)
    u = {n: sum(7*(11*j-i)*e[i]*k[j] for i, j in
                ((i,n-i) for i in range(16,n+1))) for n in range(16,36)}
    d = {n: sum(f2[n-i]*u[i] for i in range(n-14,n+1))
         for n in range(32,36)}
    v = {n: sum((7*j-119)*e[n-j]*u[j] for j in range(16,n-15)) +
         sum((119-7*i+70*(n-i))*d[i]*k[n-i] for i in range(32,n+1))
         for n in range(32,36)}
    l = k[2]*(11*sum(k[35-i]*v[i] for i in range(32,36)) +
              sum(u[i]*u[35-i] for i in range(16,20)))
    l -= 2*u[18]*sum(k[19-i]*u[i] for i in range(16,20)) + 11*k2[4]*v[33]
    return {f'G{t}':g,'K1':k,'K2':k2,'E':e,'F2':f2,'U':u,'D':d,'V':v,'L':l}


def angle(t):
    s = expansions(t)
    gaps = [(i,s[f'G{t}'][i]) for i in range(11,17)]
    return gaps, {2:s['K1'][2], 3:s['K2'][3], 18:s['U'][18], 37:s['L']}


@cache
def basis(n, i=0):
    if i == 6:
        return ((),) if n == 0 else ()
    return tuple((j,)+a for j in range(n//weights[i]+1)
                 for a in basis(n-j*weights[i], i+1))


def key(a):
    return sum(x << (6*i) for i,x in enumerate(a))


def standards(rows, limit):
    # Keep independent shifts of the final equation only. All columns
    # omitted here are a search optimization, never a proof assumption.
    homogeneous = [[(key(a),int(v)) for a,v in g.to_dict().items()
                    if sum(x*y for x,y in zip(a,weights)) == w] for w,g in rows]
    keep = set()
    for n in range(limit+1):
        ms = basis(n)
        idx = {key(m):i for i,m in enumerate(ms)}
        columns = [(i,key(a)) for i,(w,_) in enumerate(rows) if w <= n for a in basis(n-w)]
        pivots = set()
        if columns:
            mat = flint.nmod_mat(len(columns),len(ms),P)
            for j,(i,b) in enumerate(columns):
                for x,v in homogeneous[i]:
                    mat[j,idx[x+b]] = v
            reduced, rank = mat.rref()
            for j in range(rank):
                pivots.add(next(i for i in range(len(ms)) if reduced[j,i]))
        keep.update(a for i,a in enumerate(ms) if i not in pivots)
    return keep


def membership(t, degree, power, solver, top=None):
    rows, targets = angle(t)
    rows.append((degree, targets[degree]))
    limit = top or 7*power
    levels = list(range(limit+1)) if t else [limit]
    mons = [key(m) for n in levels for m in basis(n)]
    layered = t and degree == 37
    allowed = standards(rows[:-1],limit-degree) if layered else None
    # Leading monomials of earlier rows give redundant shifts by the
    # pairwise syzygies. This keeps the search matrices smaller.
    leading = []
    for w,h in rows[:-1]:
        leading.append(max(a for a in h.to_dict() if sum(b*c for b,c in zip(weights,a))==w))
    def keep(i,a):
        if i == len(leading):
            return allowed is None or a in allowed
        return not any(
            all(x >= y for x,y in zip(a,t)) for t in leading[:i])
    shifts = [(i, a) for n in levels for i,(w,_) in enumerate(rows)
              if n >= w for a in basis(n-w) if keep(i,a)]
    shifts.sort(key=lambda x: x[0] == len(rows)-1)
    data = StringIO()
    print(P,len(mons),len(shifts),len(rows),mons.index(key((0,0,0,0,0,power))),file=data)
    for m in mons:
        print(m,file=data)
    for _,f in rows:
        print(len(f),file=data)
        for a,v in f.to_dict().items():
            print(key(a),int(v),file=data)
    for i,a in shifts:
        print(i,key(a),file=data)
    print('profile:',t,degree,power,limit, len(mons),len(shifts),flush=True)
    cmd = [solver,'--layers'] if layered else [solver]
    result = subprocess.run(cmd, input=data.getvalue(), text=True, check=True, stdout=subprocess.PIPE)
    out = [{} for _ in rows]
    for (i,a),v in zip(shifts,map(int,result.stdout.split()),strict=True):
        if v:
            out[i][a] = v
    print('multipliers:', [len(c) for c in out],flush=True)
    assert R.gen(5)**power + sum(f*R.from_dict(c) for (_,f),c in zip(rows,out)) == 0
    return out


def pack(d):
    blocks = {}
    for a,c in d.items():
        tag = sum(i*j for i,j in zip(weights[2:],a[2:]))
        label = prod(p**i for p,i in zip((67,71,73,79),a[2:]))
        cell = blocks.setdefault(tag,{}).setdefault(label,{})
        cell[a[1]] = cell.get(a[1],0)+(int(c) << (8*a[0]))
    groups = []
    for tag,s in sorted(blocks.items()):
        rows = []
        for m,y in sorted(s.items()):
            digits = ','.join(str(y.get(i,0)) for i in range(max(y)+1))
            rows.append(f'({m},[{digits}])')
        groups.append('('+str(tag)+',['+','.join(rows)+'])')
    return '[\n  '+',\n  '.join(groups)+']'


def output(name, imports, title, body, suffix=''):
    ns = 'J2.SevenTen.Certificate'+suffix
    header = 'module\n\n'+''.join('public import J2.SevenTen.'+x+'\n' for x in imports)
    data = f"""{header}
/-! # {title}

Generated by tools/certificates/generate_seven_ten.py. -/

@[expose] public section
noncomputable section
namespace {ns}
open Check Check.Lanes Polynomial

set_option maxRecDepth 64000
set_option maxHeartbeats 14000000
set_option Elab.async false

{body.strip()}

end {ns}
"""
    (destination / (name+'.lean')).write_text(data)


def seq(name, rows):
    entries = list(rows.items()) if isinstance(rows,dict) else list(enumerate(rows))
    text = ''.join(f'def {name}_{i} : Tagged.Groups := {pack(f.to_dict())}\n\n' for i,f in entries)
    text += f'def {name} : ℕ → Tagged.Groups\n'
    text += ''.join(f'  | {i} => {name}_{i}\n' for i,f in entries)
    return text+'  | _ => []\n\n'


def jets(name, t, which):
    series = expansions(t)
    s = ''
    for var,m in which:
        rows = series[var]
        s += seq(var,rows)+f"""theorem {var}_test : Bundle.jetTest 73 7 {m} 5 {len(rows)}
    (input {t}) (fun i => .row ({var} i)) = true := by
  decide +kernel

"""
    output(name,['Field'],'Checking Euler recurrences in characteristic 73',s)


def proof(name, t, degree, power, cuts, multipliers):
    keys = [f'G{t} {i}' for i in range(11,17)]
    deps = ['GapsOne' if t else 'Gaps']
    extra = ''
    if t:
        key, dep = {2:('K1 2','Powers'), 3:('K2 3','Powers'),
                    18:('U 18','VariationRows'), 37:('L','VariationRows')}[degree]
        extra = f'\n    (hz : Bundle.eval (env f) (.row ({key})) = 0)'
        keys.append(key)
        deps.append(dep)
    else:
        assert not multipliers[-1]
    s = ''
    for i,key in enumerate(keys):
        s += f"""def rhs{i} : Tagged.Groups := {pack(multipliers[i])}

def pair{i} := Tagged.product (Tagged.unpack ({key})) (Tagged.unpack rhs{i})

"""
    parts = ' ++ ('.join(f'pair{i}' for i in range(len(keys)))+')'*(len(keys)-1)
    s += f"""def proposed : Tagged.Blocks :=
  ({7*power},[(label 3 ^ {power},.lit 1)])::({parts})

"""
    done = 'Tagged.Covered.start'
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        s += f"""theorem band{i} : vanish 73 (Tagged.band {a} {b} proposed) = true := by
  decide +kernel

"""
        done = f'(Tagged.Covered.next {done} (by decide) band{i})'
    s += f"""theorem complete : Tagged.Covered 73 proposed {cuts[-1]} :=
  {done}

theorem ends : Tagged.bounded {cuts[-1]} proposed = true := by decide +kernel

theorem exclude {{K : Type*}} [Field K] [CharP K 73] {{f g : Polynomial K}}
    (h : Good.Segment 7 5 17 f g) (hf : f.natDegree = 7)
    (h₁ : f.coeff 1 = 5*↑({t}:ℕ)) (hg : g.natDegree ≤ 10){extra} : False := by
"""
    for i in range(len(keys)):
        cond = 'hz' if i == 6 else (f'(gap (G := G{t}) (i := {i+11}) G{t}_test h hf h₁ hg '
                                     '(by decide) (by decide))')
        s += f'  have h{i} := Bundle.multiple {cond} rhs{i}\n'
    total = '.join ('.join(f'h{i}' for i in range(len(keys)))+')'*(len(keys)-1)
    s += f"""  have he : (env f).z 3 = 0 := Bundle.entry_zero (k := {power}) (w := {7*power})
    ({total}) (by decide : 73 ≤ 256) complete ends (by decide)
  change f.coeff 7 = 0 at he
  rw [← hf,coeff_natDegree] at he
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)) he
"""
    output(name,deps,'Power membership for the last coefficient of the degree-seven input',
           s,'.'+name)

destination = Path('J2/SevenTen')


def initial(solver):
    jets('Gaps',0,[('G0',7)])
    jets('GapsOne',1,[('G1',7)])
    jets('Powers',1,[('K1',1),('K2',2),('F2',10)])
    jets('Eleven',1,[('E',11)])
    proof('ZeroChart',0,37,8,[0,24,32,38,43,47,51,55,57],membership(0,37,8,solver))
    proof('Second',1,2,4,[0,23,32,39,44,50],membership(1,2,4,solver,49))
    proof('Third',1,3,4,[0,23,32,39,44,50],membership(1,3,4,solver,49))


def variation_rows():
    s = expansions(1)
    body = ''.join(seq(var,s[var]) for var in ['U','D','V'])
    body += f"def L : Tagged.Groups := {pack(s['L'].to_dict())}\n"
    output('VariationRows',['Field'],'Grouped coefficients for the two variations',body)


def variation_powers(solver):
    proof('Eighteen',1,18,4,[0,21,28,33,38,42,46,50,53,57],
          membership(1,18,4,solver,56))
    proof('ThirtySeven',1,37,4,[0,24,30,34,38,42,45,48,51,54,57,60,63,66,69,72,75],
          membership(1,37,4,solver,74))


if __name__ == '__main__':
    initial(sys.argv[1])
    variation_rows()
    variation_powers(sys.argv[1])
