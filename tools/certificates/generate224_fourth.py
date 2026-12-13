"""Exact coefficient elimination on the fourth and seventh degree table.

The six conjugates of E are kept together. The two coordinates E*b-2*p01
and E*s-4*p01 center the cubic condition and make its p01 degree zero.
No division by a center or their difference occurs. The final four rows
are linear in p01, allowing the last certificate to be found with only
two unbounded exponents.
"""
from fractions import Fraction
from math import comb
from pathlib import Path

import flint

from macaulay import pivots
from chart147 import Echelon, Elimination, Reduction, primitive
from linear import prime_labels, expand, combine, clear, literal, lean_list

labels = prime_labels()
J, T, A, B, D, H = labels[300:306]


def p(i, j):
    return labels[10*i+j]


def q(i, j):
    return labels[100+10*i+j]


b0, s0 = labels[400:402]
E, d = p(1, 2), p(2, 0)


def terms(e):
    for i in range(e+1):
        for j in range(e+1):
            if 2*i <= e+j and 3*j <= e+2*i:
                x = (p if e == 4 else q)(i, j)
                yield i, j, x


class Chart:
    r, G = 6, E
    relation = E**6, 3456, {1: -25}

    def __init__(self):
        self.rows = {}
        ps, qs = list(terms(4)), list(terms(7))
        for i, j, u in ps:
            for k, l, v in qs:
                if j*k-i*l:
                    self.rows.setdefault((i+k, j+l), []).append((u, v, j*k-i*l))
        for r, x in enumerate([H, D, B, A, J]):
            for i in range(r+1):
                for j in range(r-i+1):
                    k = r-i-j
                    a = comb(r, i)*comb(r-i, j)*(-1)**(k+j)
                    self.rows.setdefault((i+1+(r == 4), j+1), []).append((x, T**k, a))
        for i, x in enumerate([p(4, 4), q(7, 7), p(3, 2), q(4, 4)]):
            self.rows[0, 20+i] = [(x, 1, 1)]+([(1, 1, -1)] if i < 3 else [])
        for n in range(2, 5):
            self.rows[T**(n-1), T] = [(T**n, 1, 1), (T**(n-1), T, -1)]
        self.rows[0, 24] = [(b0, 1, 1), (E, p(2, 1), -1), (p(0, 1), 1, 2)]
        self.rows[0, 25] = [(s0, 1, 1), (E, p(3, 3), -1), (p(0, 1), 1, 4)]
        self.variables = [m for _, _, m in ps+qs if m not in (p(0, 0), q(0, 0))]
        self.variables += [J, T, A, B, D, H, T**2, T**3, T**4]


class Table(Elimination):
    def __init__(self):
        self.c = Chart()
        self.steps, self.db, self.conditions = [], [], []
        self.law = None
        self.drop = {}
        self.free = {p(0, 1), b0, p(2, 2), s0}

    def forget(self, *keys):
        self.drop[len(self.steps)] = keys
        self.db = [f for f in self.db if f[0] not in keys]
        if self.law is not None:
            self.law = self.db.index(self.c.relation)

    def corners(self):
        """Eliminate from the two extreme weight faces before moving inward."""
        self.step([(0, n) for n in range(20, 24)], [p(4, 4), q(7, 7), p(3, 2), q(4, 4)])
        self.step([(10, 9), (8, 9)], [q(6, 5), q(4, 5)])
        self.step([(9, 7), (5, 7)], [q(5, 3), q(1, 3)])
        self.step([(8, 5), (2, 5)], [q(4, 1), J])
        self.step([(7, 3), (6, 1)], [d**2, d])
        self.forget(q(5, 3), q(4, 1))
        self.c.rows[d, d] = [(d**2, 1, 1), (d, d, -1)]
        self.step([(d, d), (9, 7)], [E**6, q(5, 3)])
        assert self.law is not None
        self.step([(8, 5), (0, 24), (0, 25)], [q(4, 1), p(2, 1), p(3, 3)])

    def solve(self):
        """Solve whole layers, using only linear combinations modulo the sextic."""
        keys = sorted(self.c.rows, key=lambda ij: -sum(ij))
        rem = Reduction(self.c.relation)
        while True:
            known = {x for x, _, _ in self.db} | {E, *self.free}
            var = [x for x in self.c.variables if x not in known]

            def unknown(m):
                return any(m%x == 0 for x in var)

            products = set()
            for key in keys:
                _, pol = expand(self.db, self.c.rows[key])
                for m in rem.rem(pol):
                    while m%E == 0:
                        m //= E
                    if unknown(m):
                        products.add(m)
            allvars = sorted(products-set(var), reverse=True)+var
            targets = {m: i for i, m in enumerate(allvars)}
            tbl = Echelon(self.c, self.db, keys, targets)
            fresh = [f for f in tbl.consequences()
                     if f[0] in var and not any(unknown(m) for m in f[2])]
            # Row (3, 3) now solves p22. Rebuild its dependents in the
            # three remaining parameters, in particular the translation T = 0.
            if p(2, 2) in self.free and any(f[0] == q(0, 1) for f in fresh):
                fresh = [f for f in fresh if f[0] in (q(2, 1), q(0, 1))]
                self.commit(fresh, tbl.lines, [tbl.proof(f) for f in fresh])
                self.step([(3, 3)], [p(2, 2)])
                self.free.remove(p(2, 2))
                self.forget(*(u for u, _, pol in self.db if any(m%p(2, 2) == 0 for m in pol)))
                continue
            assert fresh
            self.commit(fresh, tbl.lines, [tbl.proof(f) for f in fresh])
            if any(f[0] == q(2, 2) for f in fresh):
                break

    def residual(self):
        self.corners()
        self.solve()
        red = Reduction(self.c.relation)
        lines, facts, certs = [], [], []
        for i, j in [(2, 4), (4, 1), (2, 2), (4, 2)]:
            den, f = expand(self.db, self.c.rows[i, j])
            scale, g = primitive(red.rem(f))
            certs.append((scale.numerator, [(len(lines), 1, scale.denominator)]))
            lines.append((i, j, den))
            facts.append((0, 1, g))
        self.commit(facts, lines, certs)
        return [f[2] for f in facts]


def powers(m):
    counts = []
    for x in (p(0, 1), b0, s0, E):
        n = 0
        while m%x == 0:
            n += 1
            m //= x
        counts.append(n)
    assert m == 1
    return counts


def phase(m):
    r, b, s, e = powers(m)
    return (e-r-b-s)%3


def monomials(n, limit, grade):
    for r in range(limit+1):
        for b in range(n-r+1):
            for s in range(n-r-b+1):
                for j in range((grade+r+b+s)%3, 6, 3):
                    yield p(0, 1)**r*b0**b*s0**s*E**j


def unit(equations):
    """Degree ten Macaulay matrix restricted to the grade of the constant.

    The modular pivots only select rows. Solve the minor over Q, check
    the complete identity, then export the integer multipliers.
    """
    red = Reduction(Chart.relation)
    idx = {m: i for i, m in enumerate(monomials(10, 1, 0))}
    rows, refs = [], []
    for i, f in enumerate(equations):
        phi = {phase(m) for m in f}
        assert len(phi) == 1
        degree = max(sum(powers(m)[:3]) for m in f)
        limit = 1-max(powers(m)[0] for m in f)
        for g in monomials(10-degree, limit, -phi.pop()):
            scale, poly = primitive(red.rem({m*g: a for m, a in f.items()}))
            row = [0]*len(idx)
            for m, a in poly.items():
                row[idx[m]] = a
            rows.append(row)
            refs.append((i, g, scale))
    rr = pivots(flint.nmod_mat(rows, 65521).transpose())
    cc = pivots(flint.nmod_mat([rows[i] for i in rr], 65521))
    matrix = flint.fmpz_mat([[rows[i][j] for i in rr] for j in cc])
    sol = matrix.solve(flint.fmpz_mat([[int(j == idx[1])] for j in cc]))
    coeff = {}
    for t, z in zip(rr, sol.entries()):
        i, g, scale = refs[t]
        if z:
            coeff[i, g] = Fraction(int(z.numerator), int(z.denominator))/scale
    den, ints = clear(coeff)
    out = {1: -den}
    for (i, g), a in ints.items():
        combine(out, a, {m*g: b for m, b in equations[i].items()})
    assert not red.rem(out)
    return -den, [(i, g, a) for (i, g), a in sorted(ints.items())]


def generate():
    table = Table()
    delta, cert = unit(table.residual())
    text = """module

public import J2.TwoTwentyFour.Fourth.System
public import J2.Check.Grouped

/-! # A rational certificate for all six angular roots at (128,224)

Generated by tools/certificates/generate224_fourth.py. All Jacobian rows
and integer combinations are recomputed by the kernel. -/

@[expose] public section
namespace J2.TwoTwentyFour.Fourth.Certificate
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def db0 : Book := []
"""
    for n,(law,rows,facts,cs) in enumerate(table.steps):
        k=n+1
        db=f'db{n}'
        prev=f'holds{n} h' if n else 'Check.start σ'
        if n in table.drop:
            drop=literal(list(table.drop[n]))
            db=f'(retain {drop} {db})'
            prev=f'retained ({prev}) {drop}'
        test=f'stage system {db}' if law is None else f'extension system {db} {law}'
        step='step' if law is None else 'extend'
        text+=f"""
def lines{k} : Lines := {lean_list(rows)}
def facts{k} : Book := {lean_list(facts)}
def certs{k} : List Cert := {lean_list(cs)}
def db{k} : Book := facts{k} ++ {db}

theorem ok{k} : {test} lines{k} facts{k} certs{k} = true := by
  decide +kernel

theorem holds{k} (h : Solution σ system) : Holds σ db{k} :=
  h.{step} ({prev}) ok{k}
"""
    groups=[[cert[j:j+8] for j in range(i,min(i+64,len(cert)),8)]
            for i in range(0,len(cert),64)]
    for i,g in enumerate(groups):
        text+=f'\ndef group{i} : List Combo := {lean_list(g)}\n'
    text+=f"""
def blocks : Groups := [{','.join('group'+str(i) for i in range(len(groups)))}]

theorem unit : nonzeroConst db{k} {table.law} [0,1,2,3] ({delta}) blocks = true := by
  decide +kernel

theorem impossible (h : Solution σ system) : False :=
  (holds{k} h).end_grouped unit

end J2.TwoTwentyFour.Fourth.Certificate
"""
    out=Path(__file__).resolve().parents[2]/'J2'/'TwoTwentyFour'/'Fourth'
    (out/'Certificate.lean').write_text(text)


if __name__ == '__main__':
    generate()
