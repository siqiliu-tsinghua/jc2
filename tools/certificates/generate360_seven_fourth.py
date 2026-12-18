#!/usr/bin/env python3
"""Split-prime certificates for the two sevenfold sites in track 90.

Requires python-flint. Index the four layers in powers of X(X-1), and
within a layer use evaluations at 0 and 1. Work over the finite algebra
F_p[s]/(s^26-W). Triangular elimination determines G from the first four
layers, giving six quadratic equations in three remaining coordinates.
A row combination up to degree four certifies -1. Lean verifies every
coefficient of the elimination and the row combination.
"""
from itertools import combinations_with_replacement as monomials
from math import prod
from pathlib import Path

from flint import nmod_poly as P

p = 5189
s = P([0, 1], p)
one = s**0
zero = s * 0

# The five possible angular marks from TwoTwentyEight.Marks.
marks = [
    (2543, 867, 3347, 3068, 1711),
    (2642, 2054, 911, 78, 3677),
    (3243, 3157, 905, 1928, 444),
    (3771, 2054, 1495, 3396, 652),
    (3797, 1367, 3406, 3869, 1678),
]


def mark(i):
    a, b, c, d, e = marks[i]
    inv = pow(a, -1, p)
    return a, b*c % p, (a*e - d*d) % p, d*inv % p, e*inv % p


def constants(i, j):
    """Solve for the ratio and its two logarithmic derivatives."""
    a, n, d, h, r = mark(i)
    b, m, e, g, t = mark(j)
    c = (-n * pow(m, -1, p)) % p
    q = d * pow(e, -1, p) % p
    W = (pow(q, 5, p) * pow(c, -2, p)) % p
    S = s**26 - W
    c = c * pow(q, -2, p) % p
    rho = (s**7 * c) % S
    inverse = (s**19 * pow(c*W, -1, p)) % S
    N = (s**12 * (c*b*pow(a, -1, p) % p)) % S
    R = (s**14 * (a*pow(c*b*W, -1, p) % p)) % S

    def velocity(h, r, g, b):
        D = r - h*h
        G = h - r
        w = (2 * ((10*D + 3*G)*g - G*b) * pow(22*D + 7*G, -1, p)) % S
        return (13*w*pow(2, -1, p) - 7*g) % S

    return S, rho, inverse, velocity(h, r, -1, N-1), velocity(g, t, 1, 1-R)


def weights(k, high, side):
    if high:
        return [-k, 1-k, 4-k, 3*k-5] if side else [5-3*k, k-4, k-1, k]
    return [0, 0, 0, k] if side else [-k, 0, 0, 0]


def source(i, j):
    """Eliminate the four layers of G. Each entry is a linear form."""
    S, r, inverse, a, b = constants(i, j)
    z, o = zero, one
    Z = [z]*4
    M = [
        [[o, z, z, z], [r, z, z, z]],
        [[r-1-a, z, z, z], [(r*b-r+1) % S, z, z, z]],
        [[z, o, z, z], [z, z, o, z]],
        [[z, z, z, o], [z, z, z, o]],
    ]
    G = [[Z, Z] for _ in range(4)]

    def equation(n, side):
        u = {k: z for k in monomials(range(4), 2)}
        if n == 0:
            u[0, 0] = 17*o
        for i in range(4):
            for j in range(4):
                high = n - i - j
                if high not in (0, 1):
                    continue
                for idx, c in enumerate(weights(17-i-4*j, high, side)):
                    if not c:
                        continue
                    for k, v in enumerate(M[i][idx//2]):
                        for m, w in enumerate(G[j][idx%2]):
                            u[tuple(sorted((k, m)))] += c*(v*w)
        return {k: v % S for k, v in u.items()}

    for n in range(4):
        for side in range(2):
            v = equation(n, side)
            f = (-inverse if side else o) * pow(17-4*n, -1, p)
            G[n][side] = [v[0, k] * f % S for k in range(4)]
            assert not any(equation(n, side).values())
    residual = [equation(n, side) for n in range(4, 7) for side in range(2)]
    return S, M, G, residual


def solve(S, equations, degree):
    """Find a combination of monomial multiples with constant value 1."""
    keys = list(monomials(range(4), degree))
    matrix = []
    for row in equations:
        for mult in monomials(range(4), degree-2):
            a = [zero]*len(keys)
            for k, t in row.items():
                a[keys.index(tuple(sorted(k + mult)))] = t
            matrix.append(a)
    size = len(matrix)
    for i in range(size):
        matrix[i] += [one if j == i else zero for j in range(size)]
    for i in range(len(keys)):
        # The quotient need not be a field. Pivot only on units.
        for j in range(i, size):
            d, u, _ = matrix[j][i].xgcd(S)
            if d == 1:
                break
        else:
            raise ValueError(f"No invertible pivot in column {i}")
        matrix[j], matrix[i] = matrix[i], [(v*u) % S for v in matrix[j]]
        for j in range(size):
            if i != j and matrix[j][i]:
                t = matrix[j][i]
                matrix[j] = [a - (v*t) % S for a, v in zip(matrix[j], matrix[i])]
    return matrix[0][len(keys):]


def packed(f):
    return sum(int(a) << (16*i) for i, a in enumerate(f))


def label(ms):
    return prod([1, 3, 5, 7][i] for i in ms)


def lean_list(items):
    return '[' + ',\n    '.join(items) + ']'


def lin(a):
    return lean_list(f'({label((k,))},{packed(f)})' for k, f in enumerate(a) if f)


def quad(d):
    return lean_list(f'({label(k)},{packed(f)})' for k, f in d.items() if f)


def render(i, j):
    S, M, G, residual = source(i, j)
    degree = 4 if i == j else 3
    v = solve(S, residual, degree)
    d = [(-S)[0], M[0][1][0][7], M[1][0][0][0], M[1][0][0][12],
         M[1][1][0][7], M[1][1][0][21]]
    aux = lean_list(f'({lin(l)},{lin(r)})' for l, r in G)
    eqs = lean_list(f'({4+m//2},{str(bool(m%2)).lower()},{quad(q)})'
                    for m, q in enumerate(residual))
    m = [label(k) for k in monomials(range(4), degree-2)]
    mult = lean_list(f'({n//len(m)},{m[n%len(m)]},{packed(-u)})'
                     for n, u in enumerate(v) if u)
    args = ','.join(map(str, d))
    return args, f"""private def proof{i}{j} : Witness :=
  ⟨{aux},
   {eqs},
   {mult}⟩

set_option maxHeartbeats 1000000 in
theorem discard{i}{j} : Obstruction ⟨{args}⟩ :=
  certified _ proof{i}{j} (by decide +kernel)
"""


def main():
    root = Path(__file__).resolve().parents[2]/'J2/Seven360/Fourth/Clock'
    table = []
    for i in range(5):
        parts = []
        for j in range(5):
            args, body = render(i, j)
            table.append((i, j, args))
            parts.append(body)
        (root/f'Pack{i}.lean').write_text(f"""module

public import J2.Seven360.Fourth.Clock.Check

/-! # Split prime certificates with first mark {i}
Generated by tools/certificates/generate360_seven_fourth.py.
-/

@[expose] public section
namespace J2.Seven360.Fourth.Clock

"""+'\n'.join(parts)+"\nend J2.Seven360.Fourth.Clock\n")
    body = "module\n\n"+''.join(f"public import J2.Seven360.Fourth.Clock.Pack{i}\n" for i in range(5))+"""
/-! # Initial values at the split prime
Generated by tools/certificates/generate360_seven_fourth.py.
-/

@[expose] public section
namespace J2.Seven360.Fourth.Clock

def data : Fin 5 → Fin 5 → Data
"""
    for i, j, args in table:
        body += f"  | {i},{j} => ⟨{args}⟩\n"
    body += """
theorem obstructions (i j : Fin 5) : Obstruction (data i j) := by
  fin_cases i <;> fin_cases j
"""
    for i, j, args in table:
        body += f"  · exact discard{i}{j}\n"
    body += '\nend J2.Seven360.Fourth.Clock\n'
    (root/'Table.lean').write_text(body)

if __name__ == '__main__':
    main()
