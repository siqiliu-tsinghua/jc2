"""Find elimination certificates for threefold roots at clock ratio 4/5.

By default regenerate the positive 11-adic fibres of degree 255.
Use --ten for the ten-degree inner column of degree 270, at prime 23.

Run from the repository root with SymPy and python-flint installed.
All expansions, Euclidean divisions, and ideal memberships are rechecked in Lean.
"""
from itertools import combinations
from math import prod
from pathlib import Path
import sys

from flint import nmod_mat
import sympy as sp

from linear import combine, grouped_cuts, lean_list, literal, prime_labels, product
from projective import groups, labels, weight_of


PRIME = 11
SLOTS = prime_labels()
X = sp.Symbol("x")
CASES = ["2030", "2111", "3120", "3201", "3051", "3132", "3213",
         "3002", "4011", "4104", "4023"]
ROOT = Path("J2/TwoFiftyFive/Triple")
LINEAR = set(CASES[-4:])
if "--ten" in sys.argv[1:]:
    PRIME = 23
    CASES = ["2042", "2123", "3014"]
    LINEAR = {"3014"}
    ROOT = Path("J2/UnitGap")


def reduced(expr, prime=PRIME):
    if not expr.free_symbols:
        return sp.Integer(int(expr) % prime)
    return sp.Poly(expr, *sorted(expr.free_symbols, key=str), modulus=prime).as_expr()


def sparse(expr, codes, prime=PRIME):
    if not expr:
        return {}
    symbols = sorted(expr.free_symbols, key=str)
    if not symbols:
        return {1: int(expr)}
    return {prod(codes[y]**i for y, i in zip(symbols, ns)): int(a)
            for ns, a in sp.Poly(expr, *symbols, modulus=prime).terms() if a}


def clean(f, prime=PRIME):
    return {m: a % prime for m, a in f.items() if a % prime}


def membership(polys, weights, target, prime=PRIME):
    """Solve one weighted membership, preferring short equations as pivots."""
    weight = weight_of(next(iter(target)), weights)
    vs = list(weights)
    terms = labels(vs, weights, weight)
    keys = {m: i for i, m in enumerate(terms)}
    cols = []
    for j, f in sorted(enumerate(polys), key=lambda t: len(t[1])):
        if not f:
            continue
        degree = weight_of(next(iter(f)), weights)
        cols.extend((j, m) for m in labels(vs, weights, weight-degree))
    k = len(cols)
    if not k:
        return None
    mat = nmod_mat(len(terms), k+1, prime)
    for i, (j, m) in enumerate(cols):
        for t, a in polys[j].items():
            mat[keys[t*m], i] = a % prime
    for t, a in target.items():
        mat[keys[t], k] = a % prime
    echelon, rank = mat.rref()
    pivot = 0
    result = []
    for i in range(rank):
        while not echelon[i, pivot]:
            pivot += 1
        if pivot == k:
            return None
        if echelon[i, k]:
            result.append((*cols[pivot], int(echelon[i, k])))
        pivot += 1
    diff = target.copy()
    for j, m, a in result:
        combine(diff, -a, {t*m: b for t, b in polys[j].items()})
    assert not clean(diff, prime)
    return result


class Certificate:
    def __init__(self, case, linear):
        self.case = case
        self.linear = linear
        n, d, l, g = map(int, case)
        codes, weights = {}, {}

        def monic(size, offset, first=1):
            result = X**size
            for i in range(first, size+1):
                y = sp.Symbol(f"v{offset+size-i}")
                codes[y] = SLOTS[offset+size-i]
                weights[y] = i
                result += y*X**(size-i)
            return result

        t, a, b, e = monic(n, 0, 2), monic(d, 8), monic(l, 16), monic(g, 24)
        clock = reduced(7*t.diff(X)*a*b*e + 3*t*a.diff(X)*b*e
                        - t*a*b.diff(X)*e - 5*t*a*b*e.diff(X))
        self.steps = []
        indices = range(n+d+l+g-2, 0, -1)
        for i in indices:
            row = clock.coeff(X, i)
            pivots = [y for y in weights if row.coeff(y).is_Integer and row.coeff(y)]
            if not pivots:
                continue
            y = pivots[-1]
            coeff = int(row.coeff(y))
            mult = -pow(coeff, -1, PRIME)
            correction = reduced((row-coeff*y)*mult)
            self.steps.insert(0, (i, mult, codes[y], 1, sparse(correction, codes)))
            weights.pop(y)
            clock, t, a, b, e = (reduced(f.subs(y, correction)) for f in (clock, t, a, b, e))
        self.rows = [(i, sparse(clock.coeff(X, i), codes)) for i in indices if clock.coeff(X, i)]
        self.source = sparse(clock.coeff(X, 0), codes)
        line = sp.Integer(1)
        if linear:
            y = sp.Symbol("r")
            codes[y], weights[y] = SLOTS[32], 1
            line = X-y

        def divide(f):
            def table(h):
                return [sparse(h.coeff(X, i), codes) for i in range(sp.degree(h, X)+1)] if h else []
            q, v = sp.div(f, t, X)
            return table(reduced(q)), table(reduced(v))

        self.left = divide(e**2)
        self.right = divide(line**7*a**4*b)

        def at(data, i):
            return data[1][i] if i < len(data[1]) else {}

        self.minors = []
        for i, j in combinations(range(n), 2):
            minor = product(at(self.left, i), at(self.right, j))
            combine(minor, -1, product(at(self.left, j), at(self.right, i)))
            if clean(minor):
                self.minors.append((i, j, clean(minor)))
        polys = [p[-1] for p in self.rows+self.minors]
        self.special = case == "4104" and not linear
        ws = {codes[y]: w for y, w in weights.items()}
        self.combos = []
        for var in ([2, 1, 8] if self.special else [None]):
            target = {SLOTS[var]: 1} if var is not None else {1: 1}
            for k in range(1, 5):
                target = clean(product(self.source, target))
                proof = membership(polys, ws, target)
                if proof is not None:
                    self.combos.append((var, k, proof))
                    print(case, int(linear), var, k, len(proof), sum(len(polys[i]) for i, _, _ in proof),
                          flush=True)
                    break
            else:
                raise ValueError((case, linear, var))

    def write(self):
        name = f"P{self.case}" + ("Linear" if self.linear else "")
        flag = str(self.linear).lower()
        namespace = "TwoFiftyFive.Triple" if PRIME == 11 else "UnitGap"
        imports = "" if PRIME == 11 else " TwoFiftyFive TwoFiftyFive.Triple"
        prime = "" if PRIME == 11 else f"  prime := {PRIME}\n"
        # Data.polys lists the clock rows first, then the minors. The last
        # group of 4023Linear alone uses 15,230 terms from those polynomials.
        sizes = [len(p[-1]) for p in self.rows+self.minors]
        blocks = [groups(combo) for _, _, combo in self.combos]
        cuts = [grouped_cuts(sizes, g, 16000) for g in blocks]
        helper = inputs = ""
        if any(cuts):
            helper = "\nmeta import J2.TwoFiftyFive.Triple.Verify\nimport J2.Check.GroupedCheck"
            inputs = "\nprivate abbrev inputs := problem.polys\n"
        text = f"""module

public import J2.TwoFiftyFive.Triple.Verify{helper}

/-! # Profile {self.case}, {'linear' if self.linear else 'constant'} phase factor

Generated by tools/certificates/generate255_triple.py{"" if PRIME == 11 else " --ten"}.
-/

@[expose] public section
namespace J2.{namespace}.{name}
open Check Polynomial{imports}
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

def problem : Data where
{prime}  m := ⟨{','.join(self.case)},{flag}⟩
  steps := {lean_list(self.steps)}
  source := {literal(self.source)}
  clockRows := {lean_list(self.rows)}
  q₁ := {lean_list(self.left[0])}
  r₁ := {lean_list(self.left[1])}
  q₂ := {lean_list(self.right[0])}
  r₂ := {lean_list(self.right[1])}
  minors := {lean_list(self.minors)}

theorem valid : problem.Valid := by
  constructor <;> decide +kernel
{inputs}"""
        for i, (v, k, _) in enumerate(self.combos):
            f = "[(1,1)]" if v is None else f"(atom {v})"
            check = "  decide +kernel"
            if cuts[i]:
                check = f"  unfold modChunk\n  verify_grouped inputs proof{i} {literal(cuts[i])}"
            text += f"""
def proof{i} : Groups := {lean_list(blocks[i])}

theorem checked{i} :
    modChunk {PRIME} problem.polys proof{i} (saturate problem.source {f} {k}) = true := by
{check}
"""
        statement = "T.coeff 2 = 0 ∧ T.coeff 1 = 0 ∧ D.coeff 0 = 0" if self.special else "False"
        lemma = "constraints" if self.special else "impossible"
        text += f"""
theorem {lemma} {{F : Type*}} [Field F] [CharP F {PRIME}] {{T D L G : Polynomial F}} {{r u c : F}}
    (h : Triple.System {' '.join(self.case)} {flag} T D L G r u c) :
    {statement} := by
  have hd := valid.derive h
"""
        if self.special:
            for i, (v, k, _) in enumerate(self.combos):
                text += f"""  have h{i} := hd.vanish {v} {k} proof{i} checked{i}
  unfold env at h{i}
  rw [value_label _ (by decide)] at h{i}
"""
            text += "  exact ⟨h0,h1,h2⟩\n"
        else:
            text += f"  exact hd.impossible {self.combos[0][1]} proof0 checked0\n"
        text += f"\nend J2.{namespace}.{name}\n"
        (ROOT / f"{name}.lean").write_text(text)

if __name__ == "__main__":
    for profile in [x for x in sys.argv[1:] if x != "--ten"] or CASES:
        if profile not in CASES:
            raise ValueError(f"unknown profile {profile}")
        for flag in range(1 + int(profile in LINEAR)):
            certificate = Certificate(profile, bool(flag))
            certificate.write()
