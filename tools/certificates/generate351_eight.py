"""Certificates for the characteristic nineteen chart at three octuple roots.

Run from the project root with python-flint. The interpolation nodes are
z, w, 0. Divided derivatives a, b, c of the light factor determine the
other derivatives by the first variation of the clock. In degree five
multiply the last six rows by 1, a, b and c. In degree two the other
factor is left entirely free and its seven coefficients are eliminated.
"""

from itertools import product
from pathlib import Path

from flint import nmod_mpoly_ctx, nmod_poly

out = Path(__file__).resolve().parents[2] / "J2/Eight351"
ring = nmod_mpoly_ctx.get(("t", "a", "b", "c", "x"), 19)
t, a, b, c, x = ring.gens()
y = 1 + t*t
u = 1 - t*t - 12*t
v = 6 - 6*t*t + 2*t
assert y*y + u*u + v*v == 0
k = y*u*v
z, w = y*y, -u*u
nodes = x*(x-z)*(x-w)
zero = nmod_poly([], 19)
one = nmod_poly([1], 19)
unit = (0, 0, 0)
linear = [unit, (1, 0, 0), (0, 1, 0), (0, 0, 1)]


def split(f):
    rows = {}
    for (i, j, h, l, r), coefficient in f.to_dict().items():
        row = rows.setdefault(r, {})
        p = row.setdefault((j, h, l), nmod_poly([], 19))
        p[i] = int(coefficient)
    return rows


def univariate(f):
    return split(f)[0][unit]


def clock(m, r):
    return (13*nodes.derivative("x")*m - nodes*m.derivative("x"))*r - 3*nodes*m*r.derivative("x")


def interpolate(s):
    d = s*v
    low = m = r = 0
    for q, h, l, j in zip((z, w, 0*t), (u**3, y**3, d*(z-w)), (d*y, d*u, -u*y), (a, b, c)):
        n = nodes//(x-q)
        e = nodes.derivative("x").compose(t, a, b, c, q)
        g = 3*q-z-w
        scale = k**2//e
        assert scale*e == k**2
        low += h*scale*n
        other = -4*(13*g + 6*j)
        m += h*scale**3*(e + (x-q)*(j-2*g))*n**2
        r += l*scale**3*(e + (x-q)*(other-2*g))*n**2
    return low, m, r


def small_rows(low):
    matrix = [[zero]*7 for _ in range(9)]
    for j in range(7):
        for i, row in split(clock(low, x**j)).items():
            if i:
                matrix[i-1][j] = row[unit]
    return matrix


def large_rows(m, r):
    monomials = sorted((q for q in product(range(4), repeat=3) if sum(q) <= 3),
                       key=lambda q: (sum(q), *q))
    rows = split(clock(m, r))
    matrix = []
    for i in range(6, 12):
        for v0 in linear:
            matrix.append([rows[i].get(tuple(j-h for h, j in zip(v0, v1)), zero)
                           for v1 in monomials])
    return matrix


def leader(row):
    return max(((x.degree(), j) for j, x in enumerate(row) if x), default=(-1, -1))


def reduce_row(row, pivot, q):
    return [f - q*g for f, g in zip(row, pivot)]


def echelon(matrix, record=False):
    """Weak Popov elimination over F19[t] with optional row multipliers."""
    basis = {}
    relations = []
    for i, row in enumerate(matrix):
        mul = [one if i == j else zero for j in range(len(matrix))] if record else []
        while True:
            degree, j = leader(row)
            if degree < 0:
                relations.append(mul)
                break
            if j not in basis or basis[j][0] > degree:
                old = basis.get(j)
                basis[j] = degree, row, mul
                if old is None:
                    break
                _, row, mul = old
            _, other, comb = basis[j]
            q = row[j]//other[j]
            row = reduce_row(row, other, q)
            mul = reduce_row(mul, comb, q)
    return basis, relations


def witness(matrix, power):
    basis, relations = echelon(matrix, True)
    target = [univariate(k)**power] + [zero]*(len(matrix[0])-1)
    row = target
    mul = [zero]*len(matrix)
    while any(row):
        degree, j = leader(row)
        bound, other, comb = basis[j]
        assert degree >= bound
        q = row[j]//other[j]
        row = reduce_row(row, other, q)
        mul = reduce_row(mul, comb, -q)
    # Reduce the multiplier degrees modulo the row syzygies.
    syzygies, _ = echelon(relations)
    while True:
        reducible = [(mul[j].degree(), j) for j, (d, _, _) in syzygies.items()
                     if mul[j].degree() >= d]
        if not reducible:
            break
        j = max(reducible)[1]
        pivot = syzygies[j][1]
        mul = reduce_row(mul, pivot, mul[j]//pivot[j])
    assert target == [sum(f*g for f, g in zip(mul, col)) for col in zip(*matrix)]
    return mul


def code(p):
    assert p.degree() < 128
    return sum(int(u) << (6*i) for i, u in enumerate(p.coeffs()))


def lines(f):
    rows = split(f)
    return [tuple(code(rows[i].get(q, zero)) for q in linear) for i in range(6)]


def generate(s):
    low, m, r = interpolate(s)
    small = witness(small_rows(low), 2)
    large = witness(large_rows(m, r), 6)
    parts = [code(univariate(p)) for p in (y, u, v, z, w, k, k**6)]
    parts += [[code(split(low)[i][unit]) for i in range(3)], list(map(code, small)),
              lines(m), lines(r),
              [tuple(map(code, large[i:i+4])) for i in range(0, len(large), 4)]]
    data = ",\n  ".join(str(part).replace("), (", "),\n    (") for part in parts)
    (out / f"Data{s}.lean").write_text(f"""module

public import J2.Eight351.Test

/-! # Characteristic nineteen certificate for label ratio {s}²

Generated by `tools/certificates/generate351_eight.py`. -/

@[expose] public section
namespace J2.Eight351.Cert

def data{s} : Record := ⟨
  {data}⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem valid{s} : data{s}.valid {s} = true := by decide +kernel

end J2.Eight351.Cert
""")


if __name__ == "__main__":
    for index in (1, 7, 8):
        generate(index)
