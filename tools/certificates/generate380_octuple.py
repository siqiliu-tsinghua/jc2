"""Rebuild the six characteristic-seven certificates in J2/Octuple380.

Run from the project root with SymPy. Every generated table and linear
combination is checked by J2.Octuple380.Test.refute in Lean.
"""
from pathlib import Path
import sympy as s
from sympy.polys.rings import ring
R, x, y = ring('x,y', s.GF(7))
o = R.one
z = R.zero


def mul(*args):
    if len(args) == 1:
        return args[0]
    u, v = args[:2]
    w = [z] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i + j] += a * b
    return mul(w, *args[2:])


def power(A, n):
    return mul(*[A] * n)


def sub(a, b):
    return [(a[i] if i < len(a) else z) - (b[i] if i < len(b) else z) for i in range(max(len(a), len(b)))]


def radial(a):
    return [i * t for i, t in enumerate(a)]


def read(f):
    """Recover U, H and the three obstructions from a normalized base."""
    f = f + [z] * (41 - len(f))
    X, Y, Z = f[1:4]
    u = [z] * 41
    h = [z] * 41
    u[0] = o
    u[7] = (5 * X) ** 7
    u[14] = (5 * Y - 4 * X ** 2) ** 7
    for i in range(1, 41):
        h[i] = sum((j * f[j] * u[i - j] - f[j] * h[i - j] for j in range(1, i + 1)))
        if i == 19:
            u[19] = 4 * h[19]
    t = sub([9 * a for a in mul(u, u)], mul(u, h))
    b = u[19]
    p = b * b - t[38]
    q = -t[39]
    r = -t[40]
    e = -h[20]
    l = -h[21] - X * h[20]
    r1 = b * b + 17 * p
    r2 = X * (b * b + 15 * p) + 18 * q - 4 * b * e
    r3 = 3 * (Y * (b * b + 13 * p) + 16 * X * q + 19 * r - 4 * b * l)
    return ([X * r2 - 2 * Y * r1, X * r3 - 9 * Z * r1, 2 * Y * r3 - 9 * Z * r2], u[:20], h)


def evaluate(A, B, E, D):
    """Eliminate W using the common factor E²D² of the Wronskian."""
    A, B, E, D = [[o * t for t in w] for w in (A, B, E, D)]
    F = mul(A, A, B, power(D, 7))
    N = mul(A, power(D, 5))
    M = mul(B, power(E, 3))
    diff = sub(N, M)
    W = sub(mul(radial(N), M), mul(radial(M), N))
    Q = mul(E, E, D, D)
    res = []
    for i, a in enumerate(W[:6]):
        res.append(a - sum((Q[j] * res[i - j] for j in range(1, min(i + 1, len(Q))))))
    res += [z] * (6 - len(res))
    f2 = mul(F, F) + [z] * 15
    eq = [res[i + 3] ** 7 - 3 * diff[3] ** 7 * f2[7 * i] for i in range(1, 3)]
    minors, U, H = read(F)
    return (diff, eq, minors, F, U, H)


families = {
    'd': ([1], [1, 5 - 3 * x], [1, x], [1, 1]),
    'eb': ([1, x + 3, 3 * x + 3], [1, x], [1, 1], [1]),
    'e': ([1, 3, 3, 1 + x, y], [1], [1, 1], [1]),
    'a': ([1, 0, 0, 1, x], [1], [1], [1]),
    'b': ([1, x, y, 1], [1, x, y], [1], [1]),
    'c': ([1, x], [1, x, 0, 1], [1], [1]),
}


def solve(ps, goal, univar=False):
    """Reduce monomial multiples in increasing total degree, retaining multipliers."""
    echelon = {}
    ids = []

    def cancel(d, c, store):
        while d:
            key = max(d, key=lambda t: (sum(t), t[1]))
            a = d[key]
            if key not in echelon:
                if store:
                    p = pow(a, -1, 7)
                    echelon[key] = ({k: b * p % 7 for k, b in d.items()}, {k: b * p % 7 for k, b in c.items()})
                return False
            for v, q in zip((d, c), echelon[key]):
                for k, b in q.items():
                    r = (v.get(k, 0) - a * b) % 7
                    if r:
                        v[k] = r
                    else:
                        v.pop(k, None)
        return True
    for degree in range(64):
        for index, P in enumerate(ps):
            if not P:
                continue
            n = degree - max(map(sum, P))
            if n < 0:
                continue
            for j in range(1 if univar else n + 1):
                i = n - j
                row = {(u + i, v + j): int(a) % 7 for (u, v), a in P.items()}
                ids.append((index, i, j))
                cancel(row, {len(ids) - 1: 1}, True)
        out = {}
        if cancel({k: -int(a) % 7 for k, a in goal.items()}, out, False):
            C = [z] * len(ps)
            for key, value in out.items():
                index, i, j = ids[key]
                C[index] += value * x ** i * y ** j
            assert sum((a * b for a, b in zip(ps, C))) == goal
            return C
    raise ValueError('no expression')


# Free coefficients are in the order A1..A4, B1..B3, E1, D1.
charts = {
    'd': '0,0,0,0,5-3*.snd,0,0,.snd,1',
    'eb': '.fst+3,3*.fst+3,0,0,.fst,0,0,1,0',
    'e': '3,3,1+.fst,.snd,0,0,0,1,0',
    'a': '0,0,1,.fst,0,0,0,0,0',
    'b': '.fst,.snd,1,0,.fst,.snd,0,0,0',
    'c': '.fst,0,0,0,.fst,0,1,0,0',
}

def pack(P, flip):
    """Use base 64 for the first variable. Chart D needs the longer second axis."""
    pieces = {}
    for (i, j), v in P.items():
        if flip:
            i, j = (j, i)
        assert i < 40
        pieces[j] = pieces.get(j, 0) + int(v) % 7 * 64 ** i
    return '[' + ','.join((str(pieces.get(j, 0)) for j in range(1 + max(pieces, default=-1)))) + ']'


def rows(P, flip):
    return '[\n    ' + ',\n    '.join((pack(w, flip) for w in P)) + ']'


def generate(name, args):
    d, eq, m, f, u, h = evaluate(*args)
    k = 7 if name == 'e' else 0
    cs = solve([d[2]] + eq + m, d[3] ** k, name not in ('b', 'e'))
    flip = name == 'd'
    label = name.capitalize()
    chart = charts[name].replace('*.', '*Form.').replace('+.', '+Form.')
    text = f"""module

public import J2.Octuple380.Certificate

/-! # A checked exclusion for chart {label}

Generated by tools/certificates/generate380_octuple.py.
-/

@[expose] public section
namespace J2.Octuple380.Test
open Polynomial Check.Lanes

def chart{label} : Chart := ⟨{chart}⟩

private def table{label} : Tables :=
  ⟨{rows(f,flip)},
   {rows(u,flip)},
   {rows(h,flip)}⟩

private def weights{label} : List (List ℕ) :=
  {rows(cs,flip)}

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem series{label} : table{label}.test chart{label} = true := by decide +kernel
private theorem combine{label} : check chart{label} table{label} {k} weights{label} = true := by decide +kernel

theorem exclude{label} {{K : Type*}} [Field K] [CharP K 7] {{A B E D : K[X]}} {{e : Form.Env K}}
    (h : chart{label}.fits e A B E D) (s : Feasible A B E D) : False :=
  refute h s series{label} combine{label}

end J2.Octuple380.Test
"""
    Path(f'J2/Octuple380/Chart{label}.lean').write_text(text)


if __name__ == "__main__":
    for name, args in families.items():
        generate(name, args)
