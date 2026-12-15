"""Small polynomial algebra for generating checked coefficient identities.

Coefficients live in F_p[A]/(P). P need not be irreducible. The generator
only divides by units and records witnesses, which Lean checks separately.
"""
from math import comb
from flint import nmod_poly


def setup(prime, modulus):
    global p, P
    p = prime
    P = modulus
    assert P.modulus() == p and P.degree() > 0


def poly(xs):
    return nmod_poly(xs, p)


class R:
    def __init__(self, x):
        if isinstance(x, R):
            self.x = x.x
        elif isinstance(x, nmod_poly):
            self.x = x % P if x.degree() >= P.degree() else x
        else:
            self.x = poly([int(x) % p])

    def __add__(self, u):
        return R(self.x + R(u).x)

    __radd__ = __add__

    def __sub__(self, u):
        return R(self.x - R(u).x)

    def __neg__(self):
        return R(-self.x)

    def __rsub__(self, u):
        return R(R(u).x - self.x)

    def __mul__(self, u):
        return R(self.x * R(u).x)

    __rmul__ = __mul__

    def __eq__(self, u):
        return self.x == R(u).x

    def __bool__(self):
        return len(self.x) > 0

    def __truediv__(self, u):
        return self * R(u).inv()

    def __rtruediv__(self, u):
        return R(u) * self.inv()

    def __pow__(self, u):
        if u < 0:
            return self.inv() ** (-u)
        return R(self.x.pow_mod(u, P))

    def inv(self):
        a, b, _ = self.x.xgcd(P)
        assert a == poly([1]), a
        return R(b)

    def unit(self):
        return self.x.gcd(P) == poly([1])

    def code(self):
        assert self.x.degree() < 255 and p <= 64
        return sum(int(v) << (6*i) for i, v in enumerate(self.x.coeffs()))


def reciprocal():
    n = P.degree()
    rev = poly(list(reversed(P.coeffs())))
    u = -rev.inverse_series_trunc(n)
    return R(poly([int(u[n-i-1]) for i in range(n)])).code(), 64*(2*n-1)


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def at(f, i):
    return f[i] if 0 <= i < len(f) else R(0)


def add(*args):
    return trim([sum(at(f, i) for f in args) for i in range(max(map(len, args)))])


def sc(f, s):
    return trim([a*s for a in f])


def mul(f, *args):
    for g in args:
        h = [R(0)] * (len(f)+len(g))
        for i, x in enumerate(f):
            if x:
                for j, y in enumerate(g):
                    if y:
                        h[i+j] += x*y
        f = trim(h)
    return f


def val(f, x):
    return sum((y*x**i for i, y in enumerate(f) if y), R(0))


def der(f):
    return [y*i for i, y in enumerate(f) if i]


def pw(f, n):
    return mul([R(1)], *([f]*n))


def diag(f, i, eps=0):
    return sum((c*comb(2*k+eps, i) for k, c in enumerate(f)
                if c and 2*k+eps >= i), R(0))


def idrow(n, i):
    return [R(int(j == i)) for j in range(n)]


def rref(rows, n, cols=None):
    """Pivot only on unit entries, preserving the right-hand side."""
    m = len(rows)
    k, pivots = 0, []
    M = [[R(x) for x in row] for row in rows]
    for j in range(n) if cols is None else cols:
        i = next((i for i in range(k, m) if M[i][j] and M[i][j].unit()), None)
        if i is None:
            assert not any(M[i][j] for i in range(k, m)), (k, j)
            continue
        M[i], M[k] = M[k], M[i]
        v = M[k]
        u = v[j].inv()
        nz = [i for i, t in enumerate(v) if t]
        for i in nz:
            v[i] *= u
        for l in range(m):
            if l == k or not M[l][j]:
                continue
            w = M[l]
            u = w[j]
            for i in nz:
                w[i] -= u*v[i]
        k += 1
        pivots.append(j)
        if k == m:
            break
    return M, pivots


def reduce_columns(columns, cols=None):
    m = len(columns[0])
    assert all(len(c) == m for c in columns)
    rows = [list(r)+idrow(m, i) for i, r in enumerate(zip(*columns))]
    return rref(rows, len(columns), cols)


def codes(row):
    return "[" + ", ".join(str(R(x).code()) for x in row) + "]"


def matrix(rows):
    return "[\n  " + ",\n  ".join(codes(r) for r in rows) + "]"
