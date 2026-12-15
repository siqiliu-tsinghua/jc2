"""Exact truncated polynomials for the six equations of the 3 to 5 angle.

Each column is a polynomial in q. Its coefficients are sparse polynomials in
prime-labelled parameters, graded by the exponent of a nilpotent element.
The Lean certificate uses six bits per coefficient of q.
"""
from collections import defaultdict
from math import comb

P = 29


def inv(n):
    return pow(n, -1, P)


class Poly(dict):
    cutoff = 1

    def __init__(self, terms=0):
        if isinstance(terms, int):
            terms = {(0, 1): terms}
        super().__init__((k, v % P) for k, v in terms.items() if v % P)

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly(other)
        data = self.copy()
        for k, v in other.items():
            data[k] = data.get(k, 0)+v
        return Poly(data)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -a for k, a in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({k: a*other for k, a in self.items()})
        data = defaultdict(int)
        for (i, m), a in self.items():
            for (j, n), b in other.items():
                if i+j < Poly.cutoff:
                    data[i+j, m*n] += a*b
        return Poly(data)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return Poly(1)
        if n % 2:
            return self*self**(n-1)
        v = self**(n//2)
        return v*v

    def divide_t(self, modulus):
        """Divide by a monic polynomial in variable 2."""
        if not modulus:
            return Poly(), self
        q = Poly()
        r = self
        while True:
            high = {(i, m >> (len(modulus)-1)): v for (i, m), v in r.items()
                    if m % (1 << (len(modulus)-1)) == 0}
            if not high:
                return q, r
            q += Poly(high)
            r -= Poly(high)*univariate(modulus)

    def sparse(self):
        assert all(i == 0 for i, m in self)
        return {m: v for (i, m), v in self.items()}


def var(m, w=0):
    return Poly({(w, m): 1})


def univariate(coeffs):
    return Poly({(0, 2**i): v for i, v in enumerate(coeffs)})


def column(xs):
    data = defaultdict(int)
    for k, row in enumerate(xs):
        for u, a in row.items():
            data[u] += a << (6*k)
    return [(u, data[u]) for u in sorted(data)]


def dot(f, g, k, weight=None):
    return sum((f[i]*g[k-i]*(weight(i, k-i) if weight else 1)
                for i in range(max(0, k-len(g)+1), min(k+1, len(f)))), Poly())


def family(m, n):
    return [univariate([comb(m, i-j)*comb(n, j) if i-j <= m else 0
                        for j in range(min(i, n)+1)]) for i in range(m+n+1)]


def response(f, u, a, c, d, modulus=None):
    """Solve triangularly, then record each multiple of the parameter relation."""
    def reduce(v):
        return v.divide_t(modulus)[1]

    def corrections(rows):
        out = []
        for row in rows:
            q, r = row.divide_t(modulus)
            assert not r
            out.append(q)
        return out

    assert f[0] == Poly(1)
    f = f+[Poly()]*(12-len(f))
    n = [u]
    for k in range(1, 25):
        n.append(reduce(dot(f, n, k, lambda i, j: 7*i-3*j)*inv(3*k)))
    n.append(a)
    bracket = [dot(f, n, k, lambda i, j: 3*j-7*i) for k in range(38)]
    p = [reduce(b*inv(7)) for b in bracket[25:]]
    cor1 = corrections([b if k < 25 else b-7*p[k-25] for k, b in enumerate(bracket)])
    h = [(12-i)*x for i, x in enumerate(f)]
    b = [p[k]+(c*h[k-1] if k else 0) for k in range(8)]
    z, low = [], []
    for k in range(8):
        phi = (7*dot(b, b, k)-6*c*dot(f, [p[r]+b[r] for r in range(8)], k-1)
               + 6*d*dot(f, h, k-1))
        r = phi-3*dot(f, z, k, lambda i, j: 21-3*i+j)
        z.append(reduce(r*inv(3*(21+k))))
        low.append(r-3*(21+k)*z[-1])
    w, y, center = [], [], []
    for k in range(33):
        b = dot(n, p, k)
        if k >= 25:
            b -= z[k-25]
        if k >= 26:
            b += 2*c*p[k-26]
        if k >= 27:
            b += c*c*h[k-27]
        r = b-dot(f, w, k)
        v = reduce(r)
        (w if k < 27 else y).append(v)
        center.append(r-v)
    return (f, n, p, z, w, y), (cor1, corrections(low), corrections(center))
