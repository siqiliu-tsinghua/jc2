"""Build the two local coefficient matrices and their left inverses.

Run from the repo root with Python 3.  No third-party packages are needed.
The Lean checker recalculates each selected row and the inverse products.
"""

from dataclasses import dataclass
from math import comb
from pathlib import Path

ROOT = Path("J2/ThreeNinetyOne/Eleven")
WIDTH = 55
DEG = 49


def axis(i):
    return tuple(int(i == j) for j in range(WIDTH))


@dataclass(frozen=True)
class Layer:
    # Reference polynomial c + s*S + t*T + w*T^2, then the scaled error.
    c: int = 0
    s: int = 0
    t: int = 0
    w: int = 0
    error: tuple = (0,) * WIDTH

    def __add__(self, other):
        return Layer(self.c+other.c, self.s+other.s, self.t+other.t, self.w+other.w,
                     tuple((x+y) % 7 for x, y in zip(self.error, other.error)))

    def __sub__(self, other):
        return self + other * (-1)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Layer(other)
        a, b = self, other
        v = [a.c*y+b.c*x for x, y in zip(a.error, b.error)]
        v[1] += a.s*b.s
        v[2] += a.s*b.t+a.t*b.s
        v[3] += a.w*b.t+a.t*b.w
        return Layer(a.c*b.c, a.c*b.s+a.s*b.c, a.c*b.t+a.t*b.c,
                     a.c*b.w+a.w*b.c+a.t*b.t, tuple(x % 7 for x in v))

    __rmul__ = __mul__

    def row(self):
        assert all(x % 7 == 0 for x in (self.c, self.s, self.t, self.w))
        v = list(self.error)
        v[0] = (v[0]+self.c//7) % 7
        return v


ZERO = Layer()


def times(a, b, n=DEG):
    return [sum((a[j]*b[i-j] for j in range(i+1)), ZERO) for i in range(n)]


def at(a, j):
    return a[j] if 0 <= j < len(a) else ZERO


def pascal(n, j):
    return comb(n, j) % 7 if 0 <= j <= n else 0


def reference(small):
    n = 13 if small else 41
    h = [Layer(pascal(n, j), pascal(11, j-2) if small else 0,
               pascal(13 if small else 34, j-7),
               5*pascal(13 if small else 27, j-14) % 7,
               axis(j+2) if j >= 2 else axis(-1)) for j in range(DEG)]
    v, z, c, e = (Layer(a, b if small else 0, error=axis(i+51))
                  for i, (a, b) in enumerate(((1, 4), (2, 2), (4, 3), (0, 0))))
    return h, v, z, c, e


def equations(small):
    h, v, z, c, e = reference(small)
    h2 = times(h, h)
    h4 = times(h2, h2)
    h5 = times(h4, h)
    h6 = times(h4, h2)
    h7 = times(h6, h)
    far = times(h6, [i*a for i, a in enumerate(h)])

    def drift(a, k=0):
        return [(8*i-48+5*k)*a[i] + v*(8*i-56+4*k)*at(a, i-1) for i in range(12)]

    d = drift(h, 1)
    u = drift(d)
    second = [2*z*(i-7)*at(h, i-2)-u[i] for i in range(12)]
    third = [6*(a-5*u[i]-4*v*at(u, i-1)-12*z*at(h, i-2)
                -24*v*z*(i-8)*at(h, i-3)) for i, a in enumerate(drift(u))]

    def strip(a, m, n, width):
        for j in range(width):
            a = [(n+j)*a[i] - a[j]*(n+j-m*(i-j))*at(h, i-j) for i in range(12)]
        return a

    a = strip(second, 7, 37, 2)
    b = strip(third, 6, 31, 3)
    y = [a[i] - c*(37*38)*sum(
        (h[j]*(far[37+i-j] - j*h7[37+i-j]) for j in range(i-1)), ZERO)
         for i in range(2, 12)]
    r = [e*b[i] - 31*32*33*sum(
        ((31+i-7*j)*h[j]*h6[31+i-j] for j in range(i-2)), ZERO)
         for i in range(3, 12)]

    w = []
    for i in range(6):
        w.append(ZERO-d[i]-sum((h[i-j]*w[j] for j in range(i)), ZERO))
    f = times(w, w, 6)
    f[2] = f[2]-z
    mean = times(times(w, times(times(f, f, 6), f, 6), 6),
                 [(1-i)*a for i, a in enumerate(f)], 6)[5]
    mat = [a.row() for a in h4[23:]+h5[28:]+[mean]+y+r]
    mat += [list(axis(j)) for j in ([4, 9] if small else [1, 9, 2])]
    return mat


def inverse(mat):
    work = [list(row)+[int(i == j) for j in range(len(mat))]
            for i, row in enumerate(mat)]
    pivots = list(range(len(mat)))
    for j in range(WIDTH):
        k = next(i for i in range(j, len(mat)) if work[i][j])
        pivots[k], pivots[j] = pivots[j], pivots[k]
        work[k], work[j] = work[j], work[k]
        t = pow(work[j][j], -1, 7)
        work[j] = [x*t % 7 for x in work[j]]
        for i, row in enumerate(work):
            if i != j and row[j]:
                work[i] = [(x-y*row[j]) % 7 for x, y in zip(row, work[j])]
    sel = pivots[:WIDTH]
    inv = [[row[WIDTH+j] for j in sel] for row in work[:WIDTH]]
    return sel, [mat[j] for j in sel], inv


def pack(row):
    return sum(x << (4*j) for j, x in enumerate(row))


def main():
    for small in (True, False):
        sel, mat, inv = inverse(equations(small))
        print(3 if small else 17, len(sel), "pivots")
        assert all(sum(a*b for a, b in zip(row, col)) % 7 == int(i == j)
                   for i, row in enumerate(inv) for j, col in enumerate(zip(*mat)))


if __name__ == "__main__":
    main()
