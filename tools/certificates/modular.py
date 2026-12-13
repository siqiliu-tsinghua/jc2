"""Sparse linear combinations over a prime field, checked in J2.Check.Modular."""
from math import prod
from linear import combine
from macaulay import monomials


def clean(p, prime):
    return {m: a % prime for m, a in p.items() if a % prime}


def minus(p, q, k, prime):
    combine(p, -k, q)
    return clean(p, prime)


class ModSpan:
    def __init__(self, prime):
        self.p = prime
        self.basis = {}

    def reduce(self, f, c=None):
        f, c = dict(f), {} if c is None else dict(c)
        for m, (q, a) in self.basis.items():
            k = f.get(m, 0)
            if k:
                f = minus(f, q, k, self.p)
                c = minus(c, a, k, self.p)
        return f, c

    def insert(self, f, c, order=None):
        f, c = self.reduce(f, c)
        if not f:
            return None
        if order is None:
            m = min(f)
        else:
            m = next((t for t in order if t in f), None)
            if m is None:
                return None
        k = pow(f[m], -1, self.p)
        self.basis[m] = ({t: a*k % self.p for t, a in f.items()},
                         {t: a*k % self.p for t, a in c.items()})
        return m


def echelon(rows, variables, prime):
    """Solve for the leading independent slots and retain residual constraints."""
    span, tail = ModSpan(prime), ModSpan(prime)
    for i, row in enumerate(rows):
        if span.insert(row, {i: 1}, variables) is None:
            tail.insert(*span.reduce(row, {i: 1}))
    solved = {m: span.reduce({m: 1}) for m in span.basis}
    return solved, list(tail.basis.values()), [m for m in variables if m not in solved]


def shifted(equations, weights, n):
    for i, (d, f) in enumerate(equations):
        if n < d:
            continue
        for exps in monomials(n-d, tuple(weights.values())):
            k = prod(m**e for m, e in zip(weights, exps))
            yield (i, k), {k*m: a for m, a in f.items()}


def ideal(equations, weights, degree, prime):
    span = ModSpan(prime)
    for t, f in shifted(equations, weights, degree):
        span.insert(f, {t: 1})
    return span
