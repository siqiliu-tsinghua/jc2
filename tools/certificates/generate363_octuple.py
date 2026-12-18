"""Prime field certificates for the height-nine 7:11 octuple.

Run from the project root with python-flint. The angular row has weights
2, 3, 4, 5 after the first coefficient is normalized. Its four residual
equations have weights 9 through 12 before normalization. Macaulay
reduction through weight 30 gives the degree-99 algebra. Multiplication
by the second coefficient provides a univariate basis for this algebra.

For each of six higher layers, keep the first available coefficient of P
as a variable. Generate the inverse of the remaining linear system over
the angular algebra. Then generate the powers, quotients, and seven
moment equations. The last elimination uses one extra variable of weight
three for the proportionality factor. All relations are checked as
polynomial identities in Lean.
"""

from collections import defaultdict
from pathlib import Path

from flint import nmod_mat, nmod_poly

OUT = Path(__file__).resolve().parents[2] / 'J2/Octuple363'
variables = (2, 3, 4, 5)


def monomials(weights, cap, exact=False):
    if not weights:
        if not exact or cap == 0:
            yield ()
        return
    w, *tail = weights
    for i in range(cap//w+1):
        for t in monomials(tail, cap-i*w, exact):
            yield (i, *t)


def weight(m, weights=variables):
    return sum(i*j for i, j in zip(m, weights))


def add(a, b):
    return tuple(i+j for i, j in zip(a, b))


def angle(p, first):
    e = (0, 0, 0, 0)
    units = [e, e]+[tuple(int(i == j) for i in range(4)) for j in range(4)]
    g = [{e:1}]
    eq = []
    for k in range(1, 13):
        t = defaultdict(int)
        for i in range(2-first, min(k, 5)+1):
            for m, a in g[k-i].items():
                t[add(units[i], m)] += (18*i-7*k)*a
        if k <= 8:
            g.append({m:a*pow(7*k, -1, p)%p for m, a in t.items() if a%p})
        else:
            g.append({})
            eq.append({m:a%p for m, a in t.items() if a%p})
    return g[:9], eq


def pivots(B):
    C, r = B.rref()
    return [next(i for i, c in enumerate(v) if c) for v in C.tolist()[:r]]


def macaulay(p, first=True, track=False):
    """Compute the angular quotient at weight thirty and separate its basis with F₂."""
    _, eqs = angle(p, first)
    cols = sorted(monomials(variables, 30, not first), key=lambda m:(weight(m), m), reverse=True)
    idx = {m:i for i, m in enumerate(cols)}
    mult = [(i, m) for i in range(4) for m in monomials(variables, 21-i, not first)]
    mat = nmod_mat(len(mult), len(cols), p)
    for j, (i, m) in enumerate(mult):
        for t, c in eqs[i].items():
            mat[j, idx[add(m, t)]] = c
    rows = pivots(mat.transpose())
    if len(cols)-len(rows) != (99 if first else 0):
        raise ValueError('bad angle dimension')
    dim = len(cols)
    table = mat.tolist()
    C = nmod_mat([table[i] for i in rows], p) if not first else mat
    if not first:
        u = nmod_mat([[int(m == (0, 0, 0, 6)) for m in cols]], p)*C.inv()
        return [(mult[r], int(v)) for r, v in zip(rows, u.tolist()[0]) if v]
    B, _ = C.rref()
    r = len(rows)
    b = B.tolist()[:r]
    piv = [next(i for i, c in enumerate(v) if c) for v in b]
    free = [i for i in range(dim) if i not in piv]
    assert len(free) == 99 and max(weight(cols[i]) for i in free) <= 28
    base = {cols[i]:j for j, i in enumerate(free)}
    desc = {cols[i]:[-int(v[j])%p for j in free] for i, v in zip(piv, b)}
    desc.update({m:[int(i == j) for i in range(99)] for m, j in base.items()})
    var = (1, 0, 0, 0)
    T = nmod_mat([desc[add(var, m)] for m in base], p)
    powers = []
    x = nmod_mat([desc[0, 0, 0, 0]], p)
    for i in range(99):
        powers.append(x.tolist()[0])
        x = x*T
    A = nmod_mat(powers, p)
    if A.rank() != 99:
        raise ValueError('not separated')
    A = A.inv()
    H = nmod_poly((-(x*A)).tolist()[0]+[1], p)
    def rep(m):
        return nmod_poly((nmod_mat([desc[m]], p)*A).tolist()[0], p)
    f = [nmod_poly([1], p)]*2+[rep(tuple(int(i == j) for i in range(4))) for j in range(4)]
    g = [f[0]]
    for i in range(1, 9):
        g.append((sum((18*j-7*i)*f[j]*g[i-j] for j in range(1, min(i, 5)+1))*pow(7*i, -1, p))%H)
    assert H.degree() == 99 and f[2] == nmod_poly([0, 1], p)
    if track:
        return H, f, g, histories(H, f, cols, idx, mult, table, rows, piv, free, desc)
    return H, f, g

def inverse(x, H):
    if x.degree() == 0:
        return nmod_poly([pow(int(x[0]), -1, H.modulus())], H.modulus())
    g, u, _ = x.xgcd(H)
    if not g.is_one():
        raise ValueError('singular')
    return u


def gauss(A, H):
    p = H.modulus()
    unit = nmod_poly([1], p)
    n = len(A)
    assert all(len(row) == n for row in A)
    rows = [row.copy()+[int(i == j)*unit for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        for j in range(i, n):
            if not rows[j][i].is_zero() and rows[j][i].gcd(H).is_one():
                break
        else:
            raise ValueError('singular')
        rows[j], rows[i] = rows[i], rows[j]
        inv = inverse(rows[i][i], H)
        rows[i] = [(inv*t)%H for t in rows[i]]
        for j in range(n):
            if j == i or rows[j][i].is_zero():
                continue
            z = rows[j][i]
            rows[j] = [r-(z*s)%H for r, s in zip(rows[j], rows[i])]
    return [r[n:] for r in rows]


def cells(m):
    return [(e, k) for e in [7, 11] for k in range(10) if m <= 4*k and 11*k <= 8*e+3*m
            and not (e == 11 and k == 9 and m == 4)]


def jac(a, b, c, d):
    return (11-d)*(a-b)-(7-b)*(c-d)


def solve_layer(m, H, f, g):
    """Choose one free coefficient, then invert the remaining angular system."""
    loc = cells(m)
    gauge, *unk = loc
    z = nmod_poly([], H.modulus())

    def coeff(e, k, i):
        j = i-k
        if e == 7:
            return jac(k, m, j, 0)*g[j] if 0 <= j < len(g) else z
        return jac(j, 0, k, m)*f[j] if 0 <= j < len(f) else z

    p = len(unk)
    lo = 2 if m == 1 else (m+3)//4
    for skip in ([p] if m == 1 else range(p, -1, -1)):
        indices = [i for i in range(lo, lo+p+1) if i != lo+skip]
        mat = [[coeff(e, k, i) for e, k in unk] for i in indices]
        try:
            inv = gauss(mat, H)
        except ValueError:
            continue
        return gauge, unk, indices, inv
    raise ValueError('bad layer '+str(m))

wts = (1, 2, 3, 4, 5, 6, 3)
zero = (0,)*7


def unit(i):
    return tuple(int(i == j+1) for j in range(7))


def combine(items):
    out = {}
    for c, A in items:
        for m, a in A.items():
            out[m] = out.get(m, 0)+c*a
    return {m:a for m, a in out.items() if a}


def times(A, B):
    out = {}
    for m, a in A.items():
        for n, b in B.items():
            t = add(m, n)
            out[t] = out.get(t, 0)+a*b
    return {m:a for m, a in out.items() if a}


def rem(A, H):
    return {m:x for m, a in A.items() if (x:=a%H)}


def angular(H, f, g):
    R = [{(k, 0):{zero:a} for k, a in enumerate(row)} for row in (f, g)]
    F, G = R
    for m in range(1, 7):
        gauge, unk, indices, inv = solve_layer(m, H, f, g)
        E = {7:F, 11:G}
        E[gauge[0]][gauge[1], m] = {unit(m):f[0]}
        rhs = [combine((-jac(a, b, k-a, m-b), times(F.get((a, b), {}), G.get((k-a, m-b), {})))
                     for a in range(k+1) for b in range(m+1)) for k in indices]
        for (e, k), row in zip(unk, inv):
            E[e][k, m] = rem(combine(zip(row, rhs)), H)
        for k in range(15):
            v = combine((jac(a, b, k-a, m-b), times(F.get((a, b), {}), G.get((k-a, m-b), {})))
                     for a in range(k+1) for b in range(m+1))
            assert not rem(v, H), (k, m)
    return R


def cut(n):
    return [(k, m) for k in range(6) for m in range(7) if 0 <= 4*k-m <= 3*n+2]


def conv(F, G, k, m, skip=False):
    return combine((1, times(F.get((a, b), {}), G.get((k-a, m-b), {})))
                     for a in range(k+1) for b in range(m+1) if not (skip and a+b == 0))


def power_data(H, F, G):
    """Form powers of F and G, then divide their rows by the triangular recurrence."""
    charts = [F, G]
    for i, j in pairs:
        charts.append({(k, m):rem(conv(charts[i], charts[j], k, m), H) for k, m in cut(4)})
    for n in range(1, 5):
        W = {}
        for k, m in cut(n):
            W[k, m] = rem(combine([(1, charts[6+n][k, m]), (-1, conv(charts[2+n], W, k, m, True))]), H)
        charts.append(W)
    return charts


def equations(H, charts):
    C = {unit(7):H**0}
    eq = []
    for n in range(1, 5):
        W = charts[10+n]
        if n < 4:
            eq.append(W[n+1, n+3])
        eq.append(combine([(1, W[n+1, n+2]), (1, times(C, W[n, n-1]))]))
    return eq

def solve_system(H, eq, K, keep):
    """Find an inverse on the surviving monomials of weight K modulo H."""
    one = H**0
    z = one*0
    cols = [m for m in monomials(wts, K, True) if all(not i or j for i, j in zip(m, keep))]
    factors = []
    rows = []
    for i, e in enumerate(eq):
        for m in monomials(wts, K-weight(next(iter(e)), wts), True):
            if any(i and not j for i, j in zip(m, keep)):
                continue
            row = {add(m, q):a for q, a in e.items()}
            if any(c in row for c in cols):
                rows.append([row.get(c, z) for c in cols])
                factors.append((i, m))
    num = len(rows)
    for j, row in enumerate(rows):
        row.extend([one*int(i == j) for i in range(num)])
    piv = []
    for i, c in enumerate(cols):
        r = len(piv)
        for j in range(r, num):
            if rows[j][i].gcd(H).is_one():
                break
        else:
            continue
        rows[r], rows[j] = rows[j], rows[r]
        t = inverse(rows[r][i], H)
        rows[r] = [(x*t)%H for x in rows[r]]
        for j in range(num):
            if j == r or not rows[j][i]:
                continue
            t = rows[j][i]
            rows[j] = [x-(t*y)%H if y else x for x, y in zip(rows[j], rows[r])]
        piv.append(i)
    return {cols[i]:[(k, a) for k, a in zip(factors, row[len(cols):]) if a] for i, row in zip(piv, rows)
            if sum(bool(x) for x in row[:len(cols)]) == 1}

def histories(H, f, cols, idx, mult, table, rows, piv, free, desc):
    """Accumulate quotient reductions with Horner evaluation in the chosen basis."""
    p = H.modulus()
    D = nmod_mat([[table[i][j] for j in piv] for i in rows], p).inv()
    shift = [idx[add(cols[i], (1, 0, 0, 0))] for i in free]
    project = {i:j for j, i in enumerate(piv)}
    def derive(P, minus):
        constants = {i:nmod_poly([], p) for i in rows}
        residual = [0]*len(free)
        for d in range(P.degree(), -1, -1):
            v = [0]*len(piv)
            y = [0]*len(free)
            for h, j in zip(residual, shift):
                if not h:
                    continue
                if j in project:
                    v[project[j]] = h
                y = [z+h*t for z, t in zip(y, desc[cols[j]])]
            y[-1] += int(P[d])
            residual = [t%p for t in y]
            a = nmod_mat([v], p)*D
            for row, r in zip(rows, a.tolist()[0]):
                if r:
                    constants[row][d] = int(r)
        assert residual == ([0]*len(free) if minus is None else desc[minus])
        weights = defaultdict(dict)
        for i, q in constants.items():
            if q:
                j, m = mult[i]
                w = weights[j]
                w[m[1:]] = w.get(m[1:], 0)+q.left_shift(m[0])
        return pack_mult(weights)
    return [derive(H, None)]+[derive(f[i], tuple(int(i == j) for j in range(2, 6))) for i in (3, 4, 5)]


def code(g):
    """Write coefficients as base-64 digits for the checked packed arithmetic."""
    return sum(int(a)<<(6*i) for i, a in enumerate(g))


def pack_mult(W):
    return [[(3**i*5**j*7**k, code(-p)) for (i, j, k), p in sorted(W[s].items()) if p] for s in range(4)]

def output(name, imports, title, body, opts=''):
    path = OUT/(name+'.lean')
    path.parent.mkdir(exist_ok=True, parents=True)
    heading = '\n'.join('public import J2.Octuple363.'+i for i in imports.split())
    source = f'''module

{heading}

/-! # {title}

Generated by tools/certificates/generate363_octuple.py.
-/

@[expose] public section
noncomputable section
namespace J2.Octuple363.Verify
open Check.Packed
open scoped Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
{opts}
{body.strip()}

end J2.Octuple363.Verify
'''
    if not path.exists() or path.read_text() != source:
        path.write_text(source)


def printer(W):
    return '['+',\n    '.join('['+',\n      '.join(f'({m},{a})' for m, a in row)+']' for row in W)+']'


def packed_angle(db):
    out = {}
    for (i, j, k, d), c in db.items():
        m = 3**j*5**k*7**d
        out[m] = out.get(m, 0)+(c<<(6*i))
    return sorted(out.items())


def head(name, src, types='Codes', tail='[]'):
    rows = '\n'.join(f'  | {i} => {src[i]}' for i in sorted(src))
    return f'def {name} : ℕ → {types}\n{rows}\n  | _ => {tail}\n'


def angle_gen():
    H, f, g, ws = macaulay(59, track=True)
    zeros = defaultdict(dict)
    for (i, m), c in macaulay(59, False):
        zeros[i][m] = (-c)%59
    w0 = [packed_angle(zeros[i]) for i in range(4)]
    items = []
    for x, label in enumerate(('flat', 'unit')):
        gs, _ = angle(59, x)
        items.append(head(label, {i:repr(packed_angle(row)) for i, row in enumerate(gs)}))
        items.append(f'''theorem {label}_verified :
    agrees 0 (topF {x}) {label} (fun _ => []) = true := by decide +kernel

theorem {label}_equations {{K : Type*}} [Field K] [CharP K 59] {{T : Charts K}}
    (h : Scheme T) (ha : T 0 1 0 = {x}) :
    ∀ i ≤ 12, Holds (assign T) (residual {x} {label} i) 0 := by
  refine equations h (by simpa using ha) (fun i hi => ?_) rfl {label}_verified
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl
''')
    items.append(f'def modulus : ℕ := {code(H)}\n')
    for i, r in enumerate(f):
        items.append(f'def a{i} : ℕ := {code(r)}')
    for i, r in enumerate(g):
        items.append(f'def b{i} : ℕ := {code(r)}')
    output('Seeds', 'Initial', 'The initial Euler recursion', '\n'.join(items))
    targets = ['[(7^6,lit 1)]', 'term [(1,modulus)]']
    targets += [f'minus (term [(1,a{i})]) [({m},lit 1)]' for i, m in zip((3, 4, 5), (3, 5, 7))]
    polys = [w0, *ws]
    for i, (target, poly) in enumerate(zip(targets, polys)):
        name = ('Flat', 'Modulus', 'Third', 'Fourth', 'Fifth')[i]
        vars = '0 flat' if not i else '1 unit'
        body = f'''def cert{name} : List Codes :=\n  {printer(poly)}

theorem verify{name} :
    obtained {vars} ({target}) cert{name} = true := by
  decide +kernel
'''
        output('Top'+name, 'Seeds', 'The '+name.lower()+' angular relation', body)
    return H, f, g

def residue_quotients(H, f, g):
    y = {}
    for k in range(1, 9):
        v = sum((18*i-7*k)*f[i]*g[k-i] for i in range(min(k, 5)+1))
        q, r = divmod(-v, H)
        assert not r
        if q:
            y[k] = f'[(1,{code(q)})]'
    return y


def prologue(H, f, g):
    body = head('baseF', {i:f'[(1,a{i})]' for i in range(6)})
    body += '\n'+head('baseG', {i:f'[(1,b{i})]' for i in range(9)})
    body += '\n'+head('companion', residue_quotients(H, f, g))
    body += """
theorem companion_test :
    agrees modulus (fun i => term (baseF i)) baseG companion = true := by
  decide +kernel
"""
    output('Companion', 'Seeds', 'The companion on the normalized angle', body)

gauge_names = (11, 13, 17, 19, 23, 29, 31)


def prime_labels():
    xs = []
    n = 67
    while len(xs) < 140:
        if all(n%i for i in range(2, int(n**.5)+1)):
            xs.append(n)
        n += 1
    return tuple(xs)


labels = prime_labels()


def marker(t, k, m):
    if t == 0 and k == (m+3)//4:
        return gauge_names[m-1]
    return labels[(m*2+t)*10+k]


def cleaned(A):
    return {i:q for i, q in A.items() if q}


def gauge(A):
    def key(m):
        x = 1
        for a, t in zip(gauge_names, m):
            x *= a**t
        return x
    return {key(m):z for m, z in A.items() if z}


def cross(A, B):
    out = {}
    for m, a in A.items():
        for n, b in B.items():
            out[m*n] = out.get(m*n, 0)+a*b
    return cleaned(out)


def quot(A, H, cap=112):
    out = {}
    for m, p in A.items():
        q, r = divmod(-p, H)
        if r:
            raise ValueError(f'bad relation {m} {r}')
        if q:
            assert q.degree() < cap
            out[m] = q
    return out


def words(A):
    return [(m, code(a)) for m, a in A.items() if a]


def as_codes(A):
    ws = words(A)
    return '['+',\n      '.join(f'({m},{a})' for m, a in ws)+']'


def base_lookup(charts, t, k, m):
    return gauge(charts[t].get((k, m), {}))


def table(charts):
    body = ['/- These tables store coefficient polynomials in the six angular parameters. -/']
    for t, C in enumerate(charts):
        rows = []
        for (k, m), c in sorted(C.items()):
            if not c or (m == 0 and t < 2):
                continue
            rows.append(f'  | {k}, {m} => {as_codes(gauge(c))}')
        if t < 2:
            rows.insert(0, '  | i, 0 => base'+('F' if t == 0 else 'G')+' i')
        body.append(f'def data{t} : ℕ → ℕ → Codes\n'+'\n'.join(rows)+'\n  | _, _ => []\n')
    body.append('def data : Data\n'+'\n'.join(f'  | {t} => data{t}' for t in range(15))+'\n  | _ => fun _ _ => []\n')
    output('Data', 'Beam Companion', 'The candidate angular coefficients', '\n'.join(body))


def solve_records(H, f, g, charts, m):
    unit = H**0
    def raw(t, k, j):
        if j < m:
            return base_lookup(charts, t, k, j)
        if ((7 if not t else 11), k) not in cells(m):
            return {}
        return {marker(t, k, m):unit}
    _, unk, indices, inv = solve_layer(m, H, f, g)
    J = {k:combine((jac(a, b, k-a, m-b), cross(raw(0, a, b), raw(1, k-a, m-b)))
          for a in range(k+1) for b in range(m+1)) for k in indices}
    out = {}
    for (e, k), row in zip(unk, inv):
        t = int(e == 11)
        w = {i:q for i, q in zip(indices, row) if q}
        A = combine([(1, base_lookup(charts, t, k, m)), (-1, raw(t, k, m)),
                   *((u, J[i]) for i, u in w.items())])
        Q = quot(A, H, 224)
        out[t, k] = (w, Q)
    return out


def layer_gen(H, f, g, charts, m, step=5):
    out = solve_records(H, f, g, charts, m)
    name = f'solve{m}'
    src = [f'def {name} : Solve := fun t k => match t,k with']
    for (t, k), (w, q) in out.items():
        src.append(f'  | {t},{k} => ({as_codes(w)},\n    {as_codes(q)})')
    src.append('  | _,_ => ([],[])\n')
    for t in range(2):
        for i in range(0, 10, step):
            src.append(f'''theorem layer{m}_{t}_{i} :
    checkCells modulus data {m} {t} {i} {step} {name} = true := by
  decide +kernel
''')
    for t in range(2):
        body = ''
        for j in range(0, 10, step):
            if j+step < 10:
                body += f'  by_cases h{j} : k < {j+step}\n'
            body += ('  · ' if j+step < 10 else '  ')
            body += f'exact checkCells_ok h hd hg (by decide) (by decide) layer{m}_{t}_{j} (by omega) (by omega)\n'
        src.append(f'''theorem angle{m}_{t} {{K : Type*}} [Field K] [CharP K 59] {{T : Charts K}}
    (h : Scheme T) (hd : root (assign T) modulus = 0) (hg : Known T data {m-1}) :
    ∀ k < 10, Fits T data {t} k {m} := by
  intro k hk
{body}''')
    src.append(f'''theorem angle{m} {{K : Type*}} [Field K] [CharP K 59] {{T : Charts K}}
    (h : Scheme T) (hd : root (assign T) modulus = 0) (hg : Known T data {m-1}) :
    Known T data {m} :=
  next_layer h hg (by decide) (angle{m}_0 h hd hg) (angle{m}_1 h hd hg)
''')
    output('Layer'+str(m), 'Data Levels', 'The angular layer of weight '+str(m), '\n'.join(src))

pairs = [(0, 0), (2, 0), (3, 3), (4, 3), (4, 4), (1, 1), (7, 7), (8, 7), (8, 8)]


def product_gen(H, charts, t, step=3):
    if t <= 10:
        a, b = pairs[t-2]
    else:
        a, b = t-8, t
    rec = {}
    for k, m in cut(4 if t <= 10 else t-10):
        u = conv(charts[a], charts[b], k, m)
        if t <= 10:
            A = combine([(1, charts[t][k, m]), (-1, u)])
        else:
            A = combine([(1, u), (-1, charts[t-4][k, m])])
        rec[k, m] = quot(gauge(A), H)
    name = f'power{t}'
    src = [f'def {name} : ℕ → ℕ → Codes']
    for (k, m), q in rec.items():
        if q:
            src.append(f'  | {k}, {m} => {as_codes(q)}')
    src.append('  | _, _ => []\n')
    for i in range(0, 7, step):
        src.append(f'''theorem test{t}_{i} :
    testProducts modulus data {t} {i} {step} {name} = true := by decide +kernel
''')
    body = ''
    for i in range(0, 7, step):
        if i+step < 7:
            body += f'  by_cases h{i} : m < {i+step}\n'
        body += ('  · ' if i+step < 7 else '  ')
        body += f'exact chunk (by decide) (by decide) test{t}_{i} (by omega) (by omega) hc\n'
    src.append(f'''theorem verified{t} : Verified modulus data {t} := by
  intro k m hm hc
{body}''')
    output('Chart'+str(t), 'Data Products', 'Verification of coefficient table '+str(t), '\n'.join(src))


def all_products():
    src = '''theorem all_verified (t : ℕ) (ht : 2 ≤ t) (hu : t ≤ 14) :
    Verified modulus data t := by
  interval_cases t
'''
    src += ''.join(f'  · exact verified{t}\n' for t in range(2, 15))
    output('AllCharts', ' '.join(f'Chart{t}' for t in range(2, 15)),
            'The checked quotient tables', src)


def all_layers():
    src = '''theorem corner_known {K : Type*} [Field K] [CharP K 59] {T : Charts K}
    (h : Scheme T) (ha : T 0 1 0 = 1) : Known T data 0 := by
  intro t ht k j hj
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
  by_cases hc : Cell t k 0
  · rw [Fits,slot,ite_eq_left hc]
    interval_cases t
    · simpa only [data,data0] using shape h ha k
    simpa only [data,data1] using companion_shape h ha k
  exact outside h (by decide) hc

theorem expanded {K : Type*} [Field K] [CharP K 59] {T : Charts K}
    (h : Scheme T) (ha : T 0 1 0 = 1) : Products T data 14 := by
  have hd := relation h ha
  have h₀ := corner_known h ha
'''
    src += ''.join(f'  have h{chr(8320+m)} := angle{m} h hd h{chr(8319+m)}\n' for m in range(1, 7))
    src += '  exact expand_all h hd h₆ all_verified\n'
    output('AllLayers', 'Identify Expand AllCharts '+' '.join(f'Layer{m}' for m in range(1, 7)),
            'Combining the six angular and thirteen power and quotient tables', src)

def endpoint(H, charts):
    items = []
    shows = []
    for i, k in ((14, 3), (11, 1)):
        z = charts[i][k, 0][zero]
        inv = inverse(z, H)
        q = quot({1:z*inv-1}, H)
        items.append(f'''theorem unit{i} : isUnit modulus (slot data {i} {k} 0)
    {code(inv)}
    {as_codes(q)} = true := by decide +kernel
''')
        shows.append(f'  have h{i} := unit_ok hd (hs {i} (by decide) {k} 0 (by decide)) unit{i}')
    raw = equations(H, charts)
    eqs = [raw[j] for j in (0, 2, 4, 1, 3, 5, 6)]
    keep = [1]*7
    removed = []
    shows += ['  have he := final_ok h hs h14 h11', '  have z0 : Gone (assign T) [] := by simp [Gone]']
    for idx, (j, l) in enumerate(((1, 10), (2, 2), (4, 1), (5, 1), (3, 2), (6, 1), (7, 1))):
        m = tuple(i*l for i in unit(j))
        data = solve_system(H, eqs, weight(m, wts), keep)
        W = defaultdict(dict)
        for (i, t), r in data[m]:
            W[i][t] = -r
        es = [{t:c for t, c in A.items() if all(not i or j for i, j in zip(t, keep))} for A in eqs]
        residual = combine([(1, {m:H**0})]+[(1, times(es[i], v)) for i, v in W.items()])
        q = quot(gauge(residual), H)
        updates = '['+',\n    '.join(f'({i},{as_codes(gauge(c))})' for i, c in W.items())+']'
        items.append(f'''def update{j} : List (ℕ × Codes) :=
  {updates}

def leftover{j} : Codes :=
  {as_codes(q)}

theorem step{j} : finish modulus (finalRow data) {removed} {gauge_names[j-1]} {l}
    update{j} leftover{j} = true := by decide +kernel
''')
        shows.append(f'  have z{idx+1} := extend z{idx} (finish_ok he hd z{idx} step{j})')
        keep[j-1] = 0
        removed.insert(0, gauge_names[j-1])
    items.append(f'''theorem disappearance : depend data {removed} = true := by decide +kernel
''')
    output('Last', 'Data FinalRows', 'Elimination in the seven remaining parameters', '\n'.join(items))
    result = '''theorem excluded {K : Type*} [Field K] [CharP K 59] {T : Charts K}
    (h : Scheme T) (ha : T 0 1 0 = 1) : ¬ Active false T := by
  have hd := relation h ha
  have hs := expanded h ha
'''+'\n'.join(shows)+'''
  apply h.inactive (dependent h hs z7 disappearance (by decide))
    (dependent h hs z7 disappearance (by decide))
  intro _
  have hz := z7 31 List.mem_cons_self
  rw [Check.value_prime _ (by decide : Nat.Prime 31)] at hz
  exact hz
'''
    output('Exclude', 'AllLayers Last', 'Exclusion after the two dilations', result)


def main():
    H, f, g = angle_gen()
    prologue(H, f, g)
    F, G = angular(H, f, g)
    charts = power_data(H, F, G)
    table(charts)
    for m in range(1, 7):
        layer_gen(H, f, g, charts, m)
    for t in range(2, 15):
        product_gen(H, charts, t)
    all_layers()
    all_products()
    endpoint(H, charts)


if __name__ == "__main__":
    main()
