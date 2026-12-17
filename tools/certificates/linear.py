"""Exact sparse linear algebra to suggest integer certificates for J2.Check.

The output is untrusted. Lean computes the equations again from the
coefficient tables, substitutes earlier facts and checks each combination.
"""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod


def prime_labels():
    return [n for n in range(67, 16384) if all(n % d for d in range(2, isqrt(n)+1))][:1536]


def combine(p, k, q):
    """In place p += k*q, with zero entries dropped."""
    for m, a in q.items():
        v = p.get(m, 0) + k*a
        if v:
            p[m] = v
        else:
            p.pop(m, None)


def product(p, q):
    out = {}
    for m, a in p.items():
        combine(out, a, {m*n: b for n, b in q.items()})
    return out


def clear(p):
    d = lcm(*(int(a.denominator) for a in p.values()))
    return d, {m: int(a.numerator)*(d//int(a.denominator)) for m, a in p.items()}


def form(f):
    x, d, p = f
    p = p.copy()
    if x:
        combine(p, -d, {x: 1})
    return p


def specialize(db, x):
    return [(x, 1, {})] + [
        (y, d, {m: a for m, a in p.items() if m % x}) for y, d, p in db
    ]


class Span:
    """Row echelon reduction tracking the multipliers of the original rows."""
    def __init__(self, rows, priority):
        self.basis = {}
        for i, p in enumerate(rows):
            rem, coeffs = self.reduce(p)
            if not rem:
                continue
            m = min(rem, key=lambda t: (t not in priority, t))
            a = Fraction(1, rem[m])
            coeffs[i] = -1
            self.basis[m] = ({n: a*v for n, v in rem.items()},
                             {j: -a*v for j, v in coeffs.items()})

    def reduce(self, p):
        p, coeffs = p.copy(), {}
        for m, (q, c) in self.basis.items():
            if m in p:
                a = p[m]
                combine(p, -a, q)
                combine(coeffs, a, c)
        return p, coeffs

    def proof(self, p):
        rem, coeffs = self.reduce(p)
        assert not rem, (p, rem)
        d, c = clear(coeffs)
        return d, [(i, 1, a) for i, a in sorted(c.items())]


def expand(db, terms):
    lookup = {x: (d, p) for x, d, p in reversed(db)}

    def get(x):
        return lookup.get(x, (1, {x: 1}))

    parts = [(get(x), get(y), a) for x, y, a in terms]
    D = lcm(*(d*e for (d, _), (e, _), _ in parts))
    result = {}
    for (d, p), (e, q), a in parts:
        combine(result, a*(D//(d*e)), product(p, q))
    return D, result


def stage(rows, db, fresh):
    coords, polynomials = [], []
    for (i, j), terms in sorted(rows.items()):
        d, p = expand(db, terms)
        if p:
            coords.append((i, j, d))
            polynomials.append(p)
    span = Span(polynomials, {x for x, _, _ in fresh if x})
    certs = [span.proof(form(f)) for f in fresh]
    used = sorted({i for _, c in certs for i, _, _ in c})
    return ([coords[i] for i in used],
            [(d, [(used.index(i), m, a) for i, m, a in c]) for d, c in certs])


def literal(x):
    if isinstance(x, dict):
        return literal(sorted(x.items()))
    if isinstance(x, list):
        return '[' + ','.join(map(literal, x)) + ']'
    if isinstance(x, tuple):
        return '(' + ','.join(map(literal, x)) + ')'
    return str(x)


def lean_list(items):
    return '[\n  ' + ',\n  '.join(literal(v) for v in items) + ']'


def split_check(lemma, count, width, *, branch=False):
    """Check successive prefixes, leaving a nonempty last block if count > 0."""
    assert width > 0
    first = "  · " if branch else "  "
    indent = " " * len(first)
    if count <= width:
        return first + "as_aux_lemma => decide +kernel"
    return f"""{first}iterate {(count-1)//width}
{indent}  apply {lemma} {width}
{indent}  · as_aux_lemma => decide +kernel
{indent}as_aux_lemma => decide +kernel"""


def split_extension(name, rows, count, row_width, proof_width):
    """Share exact expansions between several batches of congruences."""
    witness = f"\nprivate def {name} : List Check.Sum := {lean_list(rows)}\n"
    proof = f"""  apply extension_of_lines {name}
{split_check('lines_split', len(rows), row_width, branch=True)}
{split_check('batch_split', count, proof_width, branch=True)}"""
    return witness, proof


def grouped_cuts(sizes, groups, budget):
    """Estimate the work of each group by counting all input terms used."""
    cuts = []
    used = 0
    for i, group in enumerate(groups):
        cost = sum(sizes[j] for combo in group for j, _, _ in combo)
        if used and used + cost > budget:
            cuts.append(i)
            used = 0
        used += cost
    return cuts
