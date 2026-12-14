"""Generate the four characteristic-31 certificates for degree 220.

Requires python-flint. Linear algebra is only used to discover combinations.
Lean reconstructs the rows, including the two quadrics, and replays the
identities in F_31[t] without relying on the search or evaluating at points.
"""
from itertools import combinations_with_replacement
from math import comb, prod
from pathlib import Path

from flint import nmod_mat, nmod_poly
from linear import literal
from packed import encode, merge

ROOT = Path(__file__).resolve().parents[2] / 'J2' / 'TwoTwenty' / 'Verify'
MAIN = [3, 5, 7, 11]  # m, u, y, c
PLAIN = MAIN + [19, 13, 17]  # l, A, w
VARIED = MAIN + [13, 17, 19, 23, 29, 31, 37, 41]  # A, w, l*q_2, ..., l*q_7
zero, one, t = (nmod_poly(a, 31) for a in ([], [1], [0, 1]))


def head(m, n, i):
    """Coefficient of X^i in (1+X)^m (1+tX)^n."""
    return sum((comb(m, i-j)*comb(n, j)*t**j
                for j in range(max(0, i-m), min(n, i)+1)), zero)


def linear(k, h, j):
    i, r = j-1, j-2
    a, b = k[i] if i >= 0 else zero, k[r] if r >= 0 else zero
    return [
        125*(5-j)*(1-5*j)*k[j],
        25*((5-i)*(1-5*i)+5*(4-i)*(20-i))*a,
        25*(4-r)*(20-r)*b, 50*(4-r)*b,
        sum(((5*(r-p)-(23+p))*k[r-p]*h[23+p] for p in range(r+1)), zero),
        (21-5*j)*k[j], (22-5*i)*a,
    ]


def quadrics(k, m, u, y, c):
    b = [zero, 5*k[1]*m-20*u]
    for i in range(2, 5):
        b.append(5*i*k[i]*m + (i-21)*u*k[i-1]
                 - sum((b[j]*k[i-j] for j in range(1, i)), zero))
    s = 25*k[1]**2*m - 200*k[1]*u + 400*y
    return (m*y-u**2, c**2 + (3*b[2]-6*s)*c - m*b[4] + 6*b[1]*b[3]
            + 3*b[2]**2 - 15*s*b[2] + 5*s**2)


def equations(m, n, varied):
    k = [head(m*21 % 31, n*21 % 31, i) for i in range(10)]
    h = [head(m*12 % 31, n*12 % 31, i) for i in range(31)]
    return system(k, h, varied)


def system(k, h, varied=False):
    rows = [{}, {}]
    # Recover all quadratic coefficients by polarization.
    for i, j in combinations_with_replacement(MAIN, 2):
        x = [one if l in (i, j) else zero for l in MAIN]
        for row, val in zip(rows, quadrics(k, *x)):
            row[i*j] = val
    for row in rows:
        for i in MAIN:
            for j in MAIN:
                if i < j:
                    row[i*j] -= row[i*i] + row[j*j]
    if varied:
        tails = [[head(25, 0, i-j) for i in range(31)] for j in range(2, 8)]
    for i in range(10 if varied else 6):
        v = linear(k, h, i)
        if varied:
            v = v[:4] + v[5:] + [linear(k, col, i)[4] for col in tails]
        rows.append(dict(zip(VARIED if varied else PLAIN, v)))
    return [{i: c for i, c in r.items() if c} for r in rows]


def solve(rows, deg, bound, modulus, targets):
    """Restrict multiplier monomials to m,u,y,c for a small Macaulay matrix."""
    columns, coords, keys = [], {}, []
    for a in range(bound+1):
        for i, row in enumerate(rows):
            if deg == 1 and i < 2:
                continue
            labels, d = (MAIN[:2], 2) if i < 2 else (MAIN, 1)
            for b in combinations_with_replacement(labels, deg-d):
                col = {}
                for x, coef in row.items():
                    if deg == 1 and x in MAIN[:2]:
                        continue  # m = u = 0 is already known
                    val = coef*t**a
                    if modulus:
                        val %= modulus
                    for j, c in enumerate(val):
                        if c:
                            col[coords.setdefault((x*prod(b), j), len(coords))] = int(c)
                columns.append(col)
                keys.append((i, prod(b), a))

    n = len(columns)
    mat = nmod_mat(len(coords), n+len(targets), 31)
    for i, col in enumerate(columns):
        for j, c in col.items():
            mat[j, i] = c
    for i, (x, coef) in enumerate(targets):
        for j, c in enumerate(coef):
            if c:
                mat[coords[x, j], n+i] = -int(c) % 31
    mat, rank = mat.rref()
    answers = [{} for _ in targets]
    p = 0
    for i in range(rank):
        while not mat[i, p]:
            p += 1
        assert p < n, "target is outside the span"
        r, b, a = keys[p]
        for j, ans in enumerate(answers):
            if mat[i, n+j]:
                ans[r, b] = ans.get((r, b), zero) + int(mat[i, n+j])*t**a

    # Restore omitted rows and lift from a quotient ring to F_31[t].
    for (x, coef), ans in zip(targets, answers):
        rem = {x: coef}
        for (r, b), a in ans.items():
            merge(rem, a, rows[r], shift=b)
        if deg == 1:
            for i, v in enumerate(MAIN[:2]):
                if v in rem:
                    ans[len(rows)+int(bool(modulus))+i, 1] = -rem.pop(v)
        for j, a in rem.items():
            assert modulus and not a % modulus
            ans[len(rows), j] = -(a//modulus)
    return [[(r, b, encode(a)) for (r, b), a in sorted(ans.items()) if a]
            for ans in answers]


def block(entries):
    return '[' + ',\n    '.join(literal(x) for x in entries) + ']'


def generate(name, m, n, bound):
    varied = name == 'Direction'
    mixed = name == 'Mixed'
    ten = name == 'Ten'
    deg = 2 if mixed else 3
    modulus = nmod_poly([2, 21, 30, 10], 31) if mixed else None
    rows = equations(m, n, varied)
    labels = sorted((VARIED if varied else PLAIN)[2:])
    first, = solve(rows, deg, bound, modulus, [(3**deg, one)])
    tail = solve(rows, 1, bound, modulus, [(x, (t-1)**2 if ten else one) for x in labels])
    cert = block(first) + ',\n   [' + ',\n    '.join(map(block, tail)) + ']'
    ps = 'exceptional' if varied else f'(regular {m} {n} ++ [{"relation" if mixed else ""}])'
    factor = 'factor' if ten else '(lit 1)'
    check = f'clears {ps} {deg} {factor} {literal(labels)} cert{name}'
    return f"""
def cert{name} : Proof :=
  ({cert})

theorem checked{name} : {check} = true := by
  decide +kernel
"""


if __name__ == '__main__':
    data = ['''module

public import J2.TwoTwenty.Verify.Regular
public import J2.TwoTwenty.Verify.Exceptional

/-! # Generated by tools/certificates/generate220.py -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
''']
    for case in [('Ten', 10, 3, 14), ('Two', 2, 3, 14),
                 ('Mixed', 10, 2, 2), ('Direction', 13, 0, 0)]:
        data.append(generate(*case))
    data.append('\nend J2.TwoTwenty.Verify\n')
    (ROOT / 'Data.lean').write_text(''.join(data))
