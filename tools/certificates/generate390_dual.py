"""Produce a reference root for degree 13 at two poles.

Run python3 -B tools/certificates/generate390_dual.py at the repository root.
The emitted rows, bounds on supports, and inverse are verified in Lean.
"""

from math import comb

from generate390_flat import ROOT, inverse, pack
from generate390_seven import (
    FREE, ORIGIN, UNITS, digits, encode, evaluate, items, linear, literal,
    mons, splits,
)

S, T, A, B, C, I, J = UNITS
SS = tuple(2*x for x in S)
ST = tuple(x+y for x, y in zip(S, T))
FINE = (1, 1, 2, 3, 2, 4, 4)
TERMS = [m for d in range(7) for m in mons((1,)*7, d)
         if d <= 3 or sum(x*y for x, y in zip(m, FINE)) <= 6]
INDEX = (1023, 1024, 1422, 1786, 2060, 2102, 2120)
ORDER = sorted(TERMS, key=lambda m: sum(x*y for x, y in zip(m, INDEX)))
PIVOTS = list(range(35)) + [47, 48, 49, 51, 52, 57, 59]
OTHERS = [53, 54, 55, 56, 60, 61, 62, 63, 64, 66]
PRE = {m: [(a, b) for a, b in splits(m)] for m in TERMS}


class Series(dict):
    """Finite series modulo 7 with the same two cutoffs as Dual.useMon."""

    def __add__(self, other):
        if isinstance(other, int):
            other = Series({ORIGIN: other})
        r = self.copy()
        for m, x in other.items():
            r[m] = (r.get(m, 0)+x) % 7
        return Series({m: x for m, x in r.items() if x})

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __mul__(self, other):
        if isinstance(other, int):
            return Series({m: x*other % 7 for m, x in self.items() if x*other % 7})
        if not other or not self:
            return Series()
        r = {}
        for m in TERMS:
            v = sum(self.get(a, 0)*other.get(b, 0) for a, b in PRE[m]) % 7
            if v:
                r[m] = v
        return Series(r)

    __rmul__ = __mul__


def atom(m):
    return Series({m: 1})


def vector(rows, i):
    return Series({m: x[i] for m, x in rows.items() if x[i]})


def back(h, i):
    return h[i] if i >= 0 else Series()


def move(h, v, k):
    return [(8*i+5*k-48)*x+(8*i+4*k-56)*v*back(h, i-1) for i, x in enumerate(h)]


def mean(h, v):
    a = []
    for i, x in enumerate(move(h[:6], v, 1)):
        a.append(-1*x-sum(h[i-j]*a[j] for j in range(i)))
    # The mean equation at z=0 is the coefficient of a^9 - 2/9 D(a^9).
    # The factor at index 5 is -1/9. In characteristic 7 use Frobenius.
    return 3*a[0].get(ORIGIN)**7*sum(a[i]*a[5-i] for i in range(6))


def drift(h):
    v = atom(ORIGIN)
    for n in (1, 2):
        error = mean(h, v)
        assert all(sum(m) >= n for m in error)
        v -= Series({m: x for m, x in error.items() if sum(m) == n})
    assert all(sum(m) >= 3 for m in mean(h, v))
    return v


def low(h, v):
    h = h[:13]
    a = move(move(h, v, 1), v, 0)
    f = [-1*x for x in a]
    g = [6*(x-5*a[i]-4*v*back(a,i-1)) for i, x in enumerate(move(a, v, 0))]

    def strip(y, r, n, k):
        for j in range(k):
            y = [(n+j)*x-(n+j-r*(i-j))*y[j]*back(h, i-j) for i, x in enumerate(y)]
        return y[k:k+10]

    return [6*atom(I)*x for x in strip(f, 7, 37, 2)] + [
        2*atom(J)*x for x in strip(g, 6, 31, 3)]


def initial():
    h = {}
    for m, (k, t) in zip([ORIGIN, S, T, A, B, C],
                         [(0,40), (2,38), (2,39), (2,40), (3,40), (7,40)]):
        h[m] = [comb(t,j-k) % 7 if j >= k else 0 for j in range(49)]
    h[B][7] = 4
    for m, extra in [(SS,3), (ST,2)]:
        h[m] = [5*x % 7 for x in h[B]]
        h[m][7] = (h[m][7]+extra) % 7
    return h


def top(h, work, m):
    val = evaluate(h, work, m)
    v = 0
    for a, b in PRE[m]:
        hh = digits(h[a])
        p = digits(work[3][b])
        v += sum((43-7*j)*hh[j]*p[43-j] for j in range(10))
    return val + [v % 7]


def reference():
    mat = [linear_row[5:] for linear_row in linear()]
    jac = [mat[i] for i in PIVOTS]
    _, _, inv = inverse(jac)
    h = initial()
    v = drift([vector(h,j) for j in range(6)])
    raw = {m: encode(h.get(m, [])) for m in TERMS}
    work = [{} for _ in range(7)]
    rows = {}
    for degree in range(7):
        # Both low responses have an inverse multiplier, so only the
        # preceding layers of h occur in the next right hand side.
        lo = low([vector(h,i) for i in range(13)], v)
        for m in TERMS:
            if sum(m) != degree:
                continue
            rhs = [0]*47 + [x.get(m, 0) for x in lo]
            y = top(raw, work, m)
            err = [y[i]-rhs[i] for i in PIVOTS]
            sol = [-sum(x*z for x, z in zip(row, err)) % 7 for row in inv]
            u = digits(raw[m])
            for j, x in zip(FREE, sol):
                u[j] = (u[j]+x) % 7
            h[m] = u
            raw[m] = encode(u)
            y = top(raw, work, m)
            rows[m] = [(x-z) % 7 for x,z in zip(y,rhs)]
            assert all(rows[m][i] == 0 for i in PIVOTS)
            if sum(m[5:]) and m[0]+2*sum(m[1:5]) < 2:
                assert not any(u), m
    f = {m: digits(x) for m,x in work[1].items()}
    shifts = [sum((-1)**(i-k)*comb(i,k)*vector(f,i) for i in range(k,23))
              for k in range(9,13)]
    return ([vector(h,j) for j in range(49)], v, [vector(rows,i) for i in OTHERS],
            shifts, [vector({m: digits(x) for m,x in work[3].items()}, j)
                     for j in range(49)], jac, inv)


def relation(h, v, six):
    one = atom(ORIGIN)
    zero = Series()
    denom = 31*32*33

    def part(r):
        return sum((5+r-j)*h[j]*six[35+7*r-j] for j in range(2+7*r))

    def slope(r, u):
        i = 4+7*r
        return -denom*6*(12*h[i-2]+24*u*(i-8)*h[i-3])

    def upper(u):
        return denom*(part(0)*slope(1,u)-part(1)*slope(0,u))

    def divided(r):
        i = 4+7*r
        a = move(move(h[:12],v,1),v,0)
        b = [6*(x-5*a[j]-4*v*back(a,j-1)) for j,x in enumerate(move(a,v,0))]
        c = [31*x-(31-6*j)*b[0]*h[j] for j,x in enumerate(b)]
        d = 32*c[2]-(32-6)*c[1]*h[1]
        return (denom*6*((8*r-3)*a[i]+(8*r-4)*v*a[i-1])
                - 32*33*b[0]*(1-6*r)*h[i] - 33*c[1]*(2-6*r)*h[i-1]
                - d*(3-6*r)*h[i-2])

    lower = divided(0)*slope(1,v)-divided(1)*slope(0,v)
    return [upper(one)-atom(J)*lower, upper(one)-upper(zero)]


def header(source, title):
    return f"""module

public import J2.ThreeNinetyOne.Eleven.{source}

/-! # {title}

Generated by tools/certificates/generate390_dual.py.
-/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Thirteen.Dual
open Seven

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

"""


END = "\nend J2.ThreeNinetyOne.Eleven.Thirteen.Dual\n"


def terms(v):
    if len(v) <= 11:
        return literal([(m, v[m]) for m in TERMS if v.get(m)])
    return "unpack ranking " + str(sum(v.get(m, 0) << (3*i) for i,m in enumerate(ORDER)))


def emit():
    h, v, res, shifts, six, mat, inv = reference()
    rhs = res+shifts+[{},{}]+relation(h,v,six)
    data = header("ThirteenDualRows", "A reference root at two poles and its residual coefficients")
    data += "def ranking : List Mon :=\n  [" + ",\n   ".join(map(literal, ORDER)) + "]\n\n"
    data += "def root : ℕ → Terms\n"
    data += "".join(f"  | {i} => {terms(x)}\n" for i,x in enumerate(h))
    data += "  | _ => []\n\n"
    data += f"def speed := {terms(v)}\n\n"
    data += "def rhs : ℕ → Terms\n"
    data += "".join(f"  | {i} => {terms(x)}\n" for i,x in enumerate(rhs,42) if x)
    data += "  | _ => []\n\n"
    data += items("jac", map(pack, mat))
    data += items("invJac", map(pack, inv))
    name = "ThirteenDualData"
    (ROOT/(name+".lean")).write_text(data.rstrip()+"\n"+END)
    cert = header(name, "Support and constant terms at the two poles")
    cert += """theorem heads : ∀ i : Fin 49, supported 0 (root i) ∧ head (root i) = entry i := by
  decide +kernel

theorem speed_ok : supported 0 speed ∧ head speed = 1 := by decide +kernel

theorem pivot : ∀ i : Fin 42, rhs i = [] := by decide +kernel

"""
    name = "ThirteenDualHeads"
    (ROOT/(name+".lean")).write_text(cert.rstrip()+"\n"+END)
    start = 0
    for suffix, title, ends in [
            ("Powers", "The fourth and fifth power constraints", [5,11,17,23,26,30,35]),
            ("Second", "Pivots in the second and third responses", [37,39,40,42]),
            ("Others", "Ten residual response coefficients", [44,46,48,50,52]),
            ("Shift", "Four translated coefficients and the mean equation", [54,56,58]),
            ("Cross", "The two parts of the cross relation", [59,60])]:
        cert = header(name,title)
        for stop in ends:
            cert += f"""theorem check_{stop} : ∀ i : Fin {stop-start},
    Checked root speed rhs (i.val+{start}) := by
  decide +kernel

"""
            start = stop
        name = "ThirteenDual"+suffix
        (ROOT/(name+".lean")).write_text(cert.rstrip()+"\n"+END)


if __name__ == "__main__":
    emit()
