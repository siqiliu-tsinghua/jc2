"""Find a rational linear combination in a weighted Macaulay matrix."""
from functools import cache
import flint
from linear import clear


@cache
def monomials(degree, weights):
    if not weights:
        return ((),) if degree == 0 else ()
    w, *tail = weights
    return tuple((a,) + rest for a in range(degree // w + 1)
                 for rest in monomials(degree - a*w, tuple(tail)))


def pivots(matrix):
    reduced, rank = matrix.rref()
    return [next(j for j in range(reduced.ncols()) if reduced[i, j])
            for i in range(rank)]


def solve(equations, weights, period, cut, target):
    """Reduction mod 65521 is used for choosing a minor only."""
    def through(n):
        return (m for d in range(n, -1, -period) for m in monomials(d, weights))

    cols = {m: i for i, m in enumerate(through(cut))}
    rows, factors = [], []
    for i, p in enumerate(equations):
        if not p:
            continue
        degree = max(sum(a*b for a, b in zip(m, weights)) for m in p)
        for m in through(cut-degree):
            row = [0]*len(cols)
            for n, a in p.items():
                row[cols[tuple(x+y for x, y in zip(m, n))]] = a
            rows.append(row)
            factors.append((i, m))

    A = flint.nmod_mat(rows, 65521)
    r = pivots(A.transpose())
    c = pivots(flint.nmod_mat([rows[i] for i in r], 65521))
    B = flint.fmpz_mat([[rows[i][j] for i in r] for j in c])
    # A single monomial or a sparse integral target in the same grading.
    rhs = target if isinstance(target, dict) else {target: 1}
    assert rhs and rhs.keys() <= cols.keys()
    t = [rhs.get(m, 0) for m in cols]
    result = B.solve(flint.fmpz_mat([[t[j]] for j in c]))
    d, mult = clear({i: a for i, a in zip(r, result.entries()) if a})
    for j in range(len(cols)):
        assert sum(v*rows[i][j] for i, v in mult.items()) == d*t[j]
    return d, [(factors[i], a) for i, a in mult.items()]
