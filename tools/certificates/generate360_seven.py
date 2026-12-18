#!/usr/bin/env python3
"""Generate the cubic rank certificate in J2/Seven360/Cert.

Requirements: python-flint.  Only the candidate rows and multipliers are
generated here.  Their implications are checked by the Lean kernel.
"""

from array import array
from collections import defaultdict
from pathlib import Path
from flint import nmod_mpoly_ctx

DEST = Path(__file__).resolve().parents[2] / 'J2/Seven360/Cert'
ctx = nmod_mpoly_ctx.get(('Y', 'x', 't', 'u', 'v'), 17, 'lex')
Y, x, t, u, v = ctx.gens()
T = Y**3 + x*Y**2 + t*Y + u
V = Y**2 + v
M = T + V
ep = T.derivative(0)
g = 3*Y + x
Q = V**5 // T
H = (ep*V**5 - 1) // T
R = T**12 * M**9 // Y**51
clock = ep*V**5 - 1

# The five columns multiply a,d,b,c,l in this order.
E1 = [2*ep*R, 2*ep, 16*ep*V**4,
      -2*ep*Q + 10*ep*V**4 - 10*Y*V**4 + 5*H]
E2 = [2*ep**2*R.derivative(0), 0*Y, -32*g*ep*V**4,
      -2*ep**2*Q.derivative(0) + g*H - 30*g*Y*V**4 + 2*g*(ep + 2*Y)*V**4
      + 16*V**5 - 6*ep*(ep + 2*Y)**2*V**3 + 6*(g + 1)*ep*V**4
      + 10*ep*V**4 + 80*ep*Y**2*V**3]


def slices(f, n=0):
    ys = [{} for _ in range(max(n, f.degrees()[0]+1))]
    for (i, *e), val in f.to_dict().items():
        ys[i][0, *e] = int(val)
    return [ctx.from_dict(q) for q in ys]


C = slices(clock % T, 3)
E1.append(2*Y*ep)
E2.append(2*ep**2)
S = []
for row in [E1, E2]:
    S.extend(zip(*(slices(f % T, 3) for f in row)))


def terms(f):
    return {tuple(e[1:]): int(v) for e, v in f.to_dict().items()}

# The column shifts make the remainders homogeneous before dehomogenizing
# the coefficient of V in M.  We close under multiplication through degree 19.
COL = [-4, 8, 0, 0, 7]
WEIGHTS = [1, 2, 3, 2]
BOUND = 19
RADIX = 64**4


def monomials(d):
    if d < 0:
        return
    for h in range(d//3 + 1):
        for k in range((d - 3*h)//2 + 1):
            for j in range((d - 3*h - 2*k)//2 + 1):
                i = d - 3*h - 2*j - 2*k
                yield i, j, h, k


def degree(m):
    col, *exponents = m
    return COL[col] + sum(w*n for w, n in zip(WEIGHTS, exponents))


def encode(m):
    col, i, j, h, k = m
    return int(col*RADIX + i + j*64 + h*64**2 + k*64**3)


def polynomials():
    for c in C:
        for col in range(5):
            yield [(encode((col, *e)), val) for e, val in terms(c).items()]
    for row in S:
        yield [(encode((col, *e)), val)
               for col, q in enumerate(row) for e, val in terms(q).items()]


def ordered(d):
    indices = [(i, *m) for i, c in enumerate(COL) for m in monomials(d-c)]
    return sorted(indices, key=lambda m: (m[2:], m[1], m[0]))


def solve():
    indices = [m for d in range(min(COL), BOUND + 1) for m in ordered(d)]
    weights = [degree(m) for m in indices]
    encoded = [encode(m) for m in indices]
    keys = {m: i for i, m in enumerate(encoded)}
    powers = [[encode((0, *e)) for e in monomials(d)]
              for d in range(BOUND - min(COL) + 1)]
    size = len(indices)
    stripe = (1 << (16*size)) // 65535

    def red(n, k):
        # One 16-bit slot contains u + a*v, at most 272.  Its three hex
        # digits have alternating signs modulo 17.  The provisional residue
        # lies in [2,33], so subtracting 17 once suffices.
        cut = stripe >> ((size-k-1)*16)
        mask = cut * 15
        r = (n & mask) + cut*17 - ((n >> 4) & mask) + ((n >> 8) & cut)
        return r - 17*(((r + mask) >> 5) & cut)

    def build(f, shift):
        n = bytearray(2*size)
        for m, a in f:
            n[2*keys[m+shift]] = a
        return int.from_bytes(n, 'little')

    def unpack(r):
        return [(encoded[k], a) for k, a in enumerate(r.to_bytes(2*size, 'little')[::2]) if a]

    # The product of the constant clock coefficient with column d exceeds
    # the degree cutoff, leaving 14 clock rows plus 6 local rows.
    seeds = [(f, max(weights[keys[m]] for m, _ in f))
             for f in polynomials() if all(m in keys for m, _ in f)]
    assert len(seeds) == 20
    pivots, history = {}, {}
    canonical = list(range(size))
    steps = []
    start = 0
    while start < len(seeds):
        queue = defaultdict(list)
        for j in range(start, len(seeds)):
            _, d = seeds[j]
            for w in range(BOUND - d + 1):
                queue[d+w].extend((j, shift) for shift in powers[w])
        start = len(seeds)
        drops = []
        for d in sorted(queue):
            for j, shift in queue[d]:
                r = build(seeds[j][0], shift)
                used = array('I')
                while r:
                    # Intern the repeatedly recorded pivot indices.
                    k = canonical[(r.bit_length()-1)//16]
                    a = r >> (16*k)
                    if k not in pivots:
                        pivots[k] = (r, pow(a, -1, 17))
                        history[k] = (j, shift, used)
                        if weights[k] < d:
                            drops.append(k)
                        break
                    b, c = pivots[k]
                    factor = -a*c % 17
                    r = red(r + factor*b, k)
                    used.append(k*17 + factor)
                if len(pivots) == size:
                    break
            if len(pivots) == size:
                break
        print(f'{start} known rows, {len(pivots)}/{size} pivots', flush=True)
        if len(pivots) == size:
            break
        # Keeping just the twelve lowest degree drops makes the replay
        # small.  Each becomes an independent new generator in the next pass.
        for k in sorted(drops)[:12]:
            seeds.append((unpack(pivots[k][0]), weights[k]))
            steps.append(k)
    assert len(pivots) == size and len(seeds) == 92

    # Solve the triangular history over the original shifted generators.
    labels = [(j, shift) for j, shift, _ in history.values()]
    assert len(set(labels)) == size
    basis = {}
    for i, (k, (_, _, used)) in enumerate(history.items()):
        r = 1 << (16*i)
        for entry in used:
            p, a = divmod(entry, 17)
            r = red(r + a*basis[p], size-1)
        basis[k] = r

    def unit(i):
        n = 1 << (16*keys[i*RADIX])
        r = 0
        while n:
            h = (n.bit_length()-1)//16
            s = pivots[h][1] * (n >> (16*h)) % 17
            r = red(r + s*basis[h], size-1)
            n = red(n + (17-s)*pivots[h][0], h)
        return r

    def multipliers(r):
        contributions = defaultdict(list)
        for i, a in enumerate(r.to_bytes(size*2, 'little')[::2]):
            if a:
                j, shift = labels[i]
                contributions[j].append((shift, a))
        return dict(contributions)

    witnesses = [multipliers(basis[k]) for k in steps] + [multipliers(unit(i)) for i in range(5)]
    rows = [f for f, _ in seeds] + [[(i*RADIX, 1)] for i in range(5)]
    return rows, witnesses


def value(p):
    """Five-bit digits in the order of Cell.read, including the initial weight."""
    if not p:
        return 0
    d = max(sum(w*((m // 64**i) % 64) for i, w in enumerate(WEIGHTS)) for m, _ in p)
    assert d <= 23
    q = dict(p)
    n, shift = d, 5
    for k in range(d//2 + 1):
        for h in range((d-2*k)//3 + 1):
            for j in range((d-2*k-3*h)//2 + 1):
                for i in range(d-2*k-3*h-2*j + 1):
                    n += q.pop(encode((0, i, j, h, k)), 0) << shift
                    shift += 5
    assert not q
    return n


def literal(f):
    return [value([(m % RADIX, a) for m, a in f if m // RADIX == i]) for i in range(5)]


def all_rows():
    rows, ws = solve()
    # Check the extracted sparse combinations once before writing the Lean files.
    for i, w in enumerate(ws, 20):
        assert max(w) < i
        r = defaultdict(int)
        for j, mult in w.items():
            for m, a in rows[j]:
                for n, b in mult:
                    r[m+n] += a*b
        assert {k: v % 17 for k, v in r.items() if v % 17} == dict(rows[i])
    coeffs = [[value(w.get(j, [])) for j in reversed(range(i))] for i, w in enumerate(ws, 20)]
    return list(map(literal, rows)), coeffs


def render(xs):
    return ','.join('0x%x' % x if x > 32 else str(x) for x in xs)


def module(name, imports, title, body):
    header = 'module\n\n' + ''.join(
        'public import J2.Seven360.Cert.' + part + '\n' for part in imports)
    header += f"""
/-! # {title}

Generated by `tools/certificates/generate360_seven.py`.
-/

@[expose] public section
namespace J2.Seven360.Cert

"""
    (DEST / f'{name}.lean').write_text(
        header + body.strip() + '\n\nend J2.Seven360.Cert\n')


def database(rows):
    names = []
    body = ''
    for i, row in enumerate(rows):
        body += f'def r{i} : Row := ⟨{render(row)}⟩\n'
        names.append(f'r{i}')
        if i < 19:
            continue
        if i == 19:
            body += 'def db19 : List Row := [' + ','.join(reversed(names)) + ']\n'
        else:
            body += f'def db{i} := r{i}::db{i-1}\n'
    module('Rows', ['Step'], 'Candidate rows of the cubic rank certificate', body)


def batch(start, stop, ws, source):
    indices = range(start, stop)
    body = 'set_option maxRecDepth 1600\nset_option maxHeartbeats 800000\n\n'
    for j in indices:
        body += f'def w{j} : List ℕ := [{render(ws[j-20])}]\n'
    checks = [f'check db{j-1} r{j} w{j}' for j in indices]
    test = ' &&\n    ('.join(checks) + ')' * (len(checks)-1)
    body += f"""
theorem checked{start} :
    ({test}) = true := by decide +kernel

theorem derive{start} {{K : Type*}} [Field K] [CharP K 17] {{x t z y a d b c l : K}}
    (h : Known x t z y a d b c l db{start-1}) : Known x t z y a d b c l db{stop-1} := by
  have t := checked{start}
  simp only [Bool.and_eq_true] at t
  obtain ⟨{','.join(f't{j}' for j in indices)}⟩ := t
"""
    for j in indices:
        body += f'  have h := h.step t{j}\n'
    body += '  exact h\n'
    name = f'Block{start}'
    module(name, [source], f'Rank certificate, rows {start} through {stop-1}', body)
    return name


# Chunk sizes limit the number of simultaneously retained packed products.
boundaries = [20, 32, 40, 47, 53, 59, 64, 69, 73, 77, 81, 85, 89, 92, 95, 97]


def blocks(ws):
    source = 'Rows'
    for start, stop in zip(boundaries, boundaries[1:]):
        source = batch(start, stop, ws, source)


def polynomial(f):
    return value([(encode((0, *m)), a) for m, a in terms(f).items()])


def witnesses():
    polys = {'tTop': R, 'tQuot': Q, 'tRest': V**5 % T, 'tAux': H}
    for i, row in enumerate([E1, E2], 1):
        for j, f in zip('ADBCL', row):
            polys[f't{i}{j}'] = f // T
    body = ''
    for name, f in polys.items():
        xs = render(polynomial(c) for c in slices(f))
        body += f'def {name} : List ℕ := [{xs}]\n'
    module('Witness', ['Rows', 'Base'], 'Quotients in the three divisibility identities', body)


if __name__ == '__main__':
    rows, ws = all_rows()
    database(rows)
    blocks(ws)
    witnesses()
