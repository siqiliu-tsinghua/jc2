"""Generate Lean proofs for triangular rows which factor as first or second powers.

A row is the negative of the polynomial encoded by its Lean proof.
Fact numerators have integer coefficients. All cancellations, including
the indicated nonzero factors, are checked by J2.Check.FactorRow.
"""
from math import lcm, prod

from flint import fmpq
from linear import literal, prime_labels

PRIMES = prime_labels()


def denom(f):
    return lcm(*(int(c.denominator) for c in f.coeffs()))


def packed(f, keys):
    d = denom(f)
    terms = {prod(k**e for k, e in zip(keys, m) if e): int(c*d) for m, c in f.terms()}
    return d, terms


def signed(n):
    return str(n) if n >= 0 else f"({n})"


class Replay:
    """Re-evaluate solved coefficients lazily when a later pivot changes their expression."""

    def __init__(self, tags, variables, scope, db, proofs, prefix=""):
        self.tags = tags
        self.variables = variables
        self.keys = [PRIMES[k] for k in tags.values()]
        self.scope = scope
        self.db = db
        self.proofs = proofs
        self.prefix = prefix
        self.count = 0
        self.lines = []

    def inputs(self, f):
        return [v for v, e in zip(self.tags, f.degrees()) if e > 0 and v in self.db]

    def substitute(self, f, needed):
        for v in needed:
            old = self.db[v]
            deps = self.inputs(old)
            if deps:
                val, scale = self.substitute(old, deps)
                self.record(v, val, deps, self.proofs[v], scale, fmpq(-denom(old), denom(val)))
        ds = [denom(self.db[v]) if v in needed else 1 for v in self.tags]
        scale = lcm(*(prod(d**e for d, e in zip(ds, m) if e) for m in f.monoms()))
        return f.compose(*(self.db[v] if v in needed else x for v, x in self.variables.items())), scale

    def record(self, v, val, deps, row, scale, ratio, power=1, unit=None):
        self.count += 1
        tag = f"{self.prefix}{self.count:03d}"
        fact = f"r{tag}"
        data = literal((PRIMES[self.tags[v]], *packed(val, self.keys)))
        hs = "(start σ)"
        for q in deps:
            hs = f"({hs}.cons {self.proofs[q]})"
        if unit:
            test = f"factorRow ({row}) ({unit}) 16 {scale} {power}"
        elif power == 1:
            test = f"simpleRow ({row}) {scale}"
        else:
            test = f"powerRow ({row}) {scale} {power}"
        test += f" {ratio.denominator} {signed(ratio.numerator)} {fact}"
        self.lines.append(f"""def {fact} : Fact := {data}

theorem {self.scope}.ok{tag} (h : {self.scope} σ) : eval σ (form {fact}) = 0 :=
  {hs}.{test} (by decide +kernel)""")
        self.proofs[v] = f"h.ok{tag}"
        self.db[v] = val

    def step(self, v, raw, row, power, factor=None, unit=None):
        assert v not in self.db
        deps = self.inputs(raw)
        f, scale = self.substitute(raw, deps)
        if factor is not None:
            assert unit
            f = f/factor
        k = list(self.tags).index(v)
        df = f.derivative(k)
        lc = df if power == 1 else df.derivative(k)/2
        lam = lc.coefficient(0)
        assert lc.is_constant() and lam
        val = self.variables[v] - (f/lc if power == 1 else df/(2*lc))
        assert f == lc*(self.variables[v]-val)**power
        self.record(v, val, deps, row, scale, lam/((-denom(val))**power), power, unit)
        return val
