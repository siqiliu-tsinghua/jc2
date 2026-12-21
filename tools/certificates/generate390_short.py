"""Certificates for the cubic equations and three low entries at exponent 7.

Run with python-flint. ShortEvaluation links these rows to the polynomial
identities. Lean verifies every substitution and ideal membership in the trace.
"""

from math import prod
from pathlib import Path

from flint import fmpz_mod_mpoly_ctx, nmod_mat


R = fmpz_mod_mpoly_ctx.get(
    ["p", "v", "q", "k", "z", "a", "r1", "r2", "g3", "g4", "g5", "g6"], 7)
variables = R.gens()
p, v, q, k, z, a, r1, r2, g3, g4, g5, g6 = variables
primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
one = p**0
zero = one*0
weights = [1, 1, 2, 3, 2, 3, 1, 2, 3, 4, 5, 6]


def equations():
    g = [one, 3*p, q, g3, g4, g5, g6]
    r = [one, r1, r2, k]
    rows = [
        sum((7*j-2*i)*r[j]*g[i-j] for j in range(4) if 0 <= i-j <= 6)
        - (a*g[i-3] if i >= 3 else zero)
        for i in range(1, 10)]
    h = [sum(g[j]*g[l]*g[i-j-l] for j in range(i+1) for l in range(i+1-j))
         for i in range(5)]

    def shift(t, j):
        return [(8*i+5*j-48)*c+(8*i+4*j-56)*v*(t[i-1] if i else zero)
                for i, c in enumerate(t)]

    drive = shift(shift(h, 1), 0)
    low = [2*z*(i-7)*(h[i-2] if i >= 2 else zero)-c for i, c in enumerate(drive)]
    for j in range(2):
        low = [(37+j)*c-low[j]*(37+j-7*(i-j))*(h[i-j] if i >= j else zero)
               for i, c in enumerate(low)]
    return rows+low[2:]+[g4]


def monomial(exp):
    return prod((x**d for x, d in zip(variables, exp) if d), start=one)


def index(exp):
    return prod(x**d for x, d in zip(primes, exp))


def weight(poly):
    degrees = {sum(w*n for w, n in zip(weights, e)) for e in poly.to_dict()}
    assert len(degrees) == 1
    return degrees.pop()


def free(degree):
    """The remaining four variables have weights one, one, two, three."""
    for l in range(degree//3+1):
        for j in range((degree-3*l)//2+1):
            for i in range(degree-3*l-2*j+1):
                yield (degree-3*l-2*j-i, i, j, l) + (0,)*8


class Trace:
    def __init__(self):
        self.start = equations()
        self.rows = self.start[:]
        self.trace = []
        self.rules = {}
        self.free_rows = []

    def record(self, target, power, proof):
        assert target and not (target**power + sum(c*m*self.rows[j] for j, m, c in proof))
        self.trace.append((target, power, proof))
        self.rows.append(target)
        return len(self.rows)-1

    def reduce(self, i, pivot=None):
        # Solve one linear pivot after the previous triangular substitutions.
        term = self.rows[i]
        proof = [(i, one, 1)]
        for var, row in self.rules.items():
            for e, c in term.to_dict().items():
                if not e[var]:
                    continue
                assert e[var] == 1
                m = monomial(e[:var]+(0,)+e[var+1:])
                term -= int(c)*m*self.rows[row]
                proof.append((row, m, -int(c)))
        scale = 1
        if pivot is not None:
            scale = pow(int(term.to_dict()[next(iter(variables[pivot].to_dict()))]), -1, 7)
        row = self.record(scale*term, 1, [(j, m, -scale*c % 7) for j, m, c in proof])
        if pivot is None:
            self.free_rows.append(row)
        else:
            self.rules[pivot] = row

    def derive(self, target, power, start=None):
        # Solve the homogeneous linear system of polynomial multiples over F7.
        left = target - (self.rows[start] if start is not None else zero)
        if not left:
            self.record(target, 1, [(start, one, 6)])
            return
        degree = weight(left)*power
        mons = list(free(degree))
        positions = {e: i for i, e in enumerate(mons)}
        rows, tags = [], []
        for j in reversed(self.free_rows):
            terms = self.rows[j].to_dict()
            for e in free(degree-weight(self.rows[j])):
                row = [0]*len(mons)
                for u, c in terms.items():
                    row[positions[tuple(i+k for i, k in zip(e, u))]] = int(c)
                rows.append(row)
                tags.append((j, e))
        rhs = (-(left**power)).to_dict()
        rows.append([int(rhs.get(m, 0)) for m in mons])
        rr, _ = nmod_mat(rows, 7).transpose().rref()
        proof = [(start, one, 6)] if start is not None else []
        for i in range(rr.nrows()):
            c = int(rr[i, len(tags)])
            if c:
                pos = next((j for j in range(len(tags)) if rr[i, j]), None)
                if pos is None:
                    raise ValueError((target, power))
                j, e = tags[pos]
                proof.append((j, monomial(e), c))
        row = self.record(target, power, proof)
        if start is None:
            self.free_rows.append(row)

    def solve(self):
        for i, pivot in [(0, 6), (1, 7), (9, 4), (10, 8), (2, 5),
                         (3, 9), (4, 10), (5, 11)]:
            self.reduce(i, pivot)
        for i in [11, 12, 7, 8]:
            self.reduce(i)
        self.derive(p*v-p**2, 8)
        self.derive(q-3*p**2, 5)
        self.derive(k*p-3*p**4, 1)
        for pivot, val in [(6, 4*p), (7, 6*p**2), (4, p**2-v**2), (5, k+3*p**3),
                           (8, p**3), (9, zero), (10, zero), (11, zero)]:
            self.derive(variables[pivot]-val, 1, self.rules[pivot])


def code(poly):
    terms = sorted((index(e), int(c)) for e, c in poly.to_dict().items())
    return "[" + ",".join(f"({j},{c if c < 4 else c-7})" for j, c in terms) + "]"


def group(xs, n, sep):
    return ["[" + sep.join(xs[j:j+n]) + "]" for j in range(0, len(xs), n)]


def generate():
    trace = Trace()
    trace.solve()
    eqs = ",\n   ".join(map(code, trace.start))
    rows = []
    count = len(trace.start)
    for i, (target, power, proof) in enumerate(trace.trace):
        sums = []
        for j, m, c in proof:
            loc = j+i if j < count else count+i-j-1
            sums.append(f"({loc},{index(next(iter(m.to_dict())))},{c})")
        groups = ",\n      ".join(group(group(sums, 6, ","), 6, ",\n       "))
        rows.append(f"⟨{code(target)}, {power},\n     [{groups}]⟩")
    lines = ",\n   ".join(rows)
    return f"""module

public import J2.ThreeNinetyOne.Eleven.ShortCode

/-! # Generated by tools/certificates/generate390_short.py -/

@[expose] public section
namespace J2.ThreeNinetyOne.Eleven.Short.Solve

/-- The last input comes from coefficient seven and the nonzero cubic parameter. -/
def input : List Check.Sum :=
  [{eqs}]

def trace : List Line :=
  [{lines}]

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem rows_checked : check (input.take 12) = true := by decide +kernel

theorem verified : chain input trace = true := by decide +kernel

end J2.ThreeNinetyOne.Eleven.Short.Solve
"""


if __name__ == "__main__":
    directory = Path(__file__).resolve().parents[2] / "J2/ThreeNinetyOne/Eleven"
    (directory / "ShortCertificate.lean").write_text(generate())
