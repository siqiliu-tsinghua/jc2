"""Suggest small modular identities by eliminating ordinary pivots.

All polynomials are homogeneous with positive weights. For the search only,
put the last variable equal to 1. A strict drop in weight then amounts to
cancelling one or more powers of that variable on homogenizing. Keep just
these steps in the output and replay each identity before emitting it.
"""

from collections import deque
from math import prod
from linear import combine, grouped_cuts, lean_list, literal
from macaulay import monomials


def search(inputs, variables, prime, cap, *, eliminated=(), drops=None):
    """Each input maps a product of prime labels to its integral coefficient.

    Omit variables already solved for, keeping the original weights and period.
    The final variable is still the one that is cancelled. If drops is
    given, return the first such weight drops instead of looking for a unit.
    """
    period = len(variables)
    weights = tuple(i for i in range(1, period) if i not in eliminated)
    free = [variables[i-1] for i in weights]
    levels = [deque() for _ in range(cap+1)]
    # A packed exponent vector supplies a tie-breaker within a weight.
    # The order is compatible with multiplication up to the cut.
    assert cap < 256
    def pack(es):
        return sum(e << (8*i) for i, e in enumerate(es))

    codes, columns = {}, [[] for _ in range(period)]
    for degree in range(cap+1):
        for es in monomials(degree, weights):
            m = (degree, pack(es))
            columns[degree % period].append(m)
            codes[m] = prod(x**i for x, i in zip(free, es))
    for group in columns:
        group.sort(key=lambda m: (-m[0], m[1]))
    labels = {v: k for k, v in codes.items()}

    polys = []
    last = variables[-1]
    for i, f in enumerate(inputs):
        row, w = {}, None
        for m, c in f.items():
            if c % prime == 0:
                continue
            count = 0
            while m % last == 0:
                m //= last
                count += 1
            k = labels[m]
            assert w is None or w == k[0]+period*count
            w = k[0]+period*count
            row[k] = c % prime
        assert row and max(row)[0] == w
        levels[w].append((-i-1, -1))
        polys.append(row)

    pivots, rows, history = {}, [], []
    targets = set()
    while any(levels):
        degree = next(i for i, level in enumerate(levels) if level)
        src, var = levels[degree].popleft()
        if src < 0:
            p = polys[-src-1].copy()
        else:
            p = {(w+weights[var], word+(1 << (8*var))): c
                 for (w, word), c in rows[src].items()}
        used, row = {}, {}
        for key in columns[degree % period]:
            a = p.get(key, 0) % prime
            if not a:
                continue
            if key in pivots:
                j = pivots[key]
                used[j] = a
                combine(p, -a, rows[j])
            else:
                row[key] = a
        if not row:
            continue
        lead = next(iter(row))
        scale = pow(row[lead], -1, prime)
        idx = len(rows)
        pivots[lead] = idx
        rows.append({k: a*scale % prime for k, a in row.items()})
        history.append((degree, src, var, used, scale))
        if drops is None:
            if lead == (0, 0):
                targets.add(idx)
                break
        elif degree > lead[0]:
            targets.add(idx)
            if len(targets) == drops:
                break
        for j, w in enumerate(weights):
            if lead[0]+w <= cap:
                levels[lead[0]+w].append((idx, j))
    else:
        if drops is not None:
            raise ArithmeticError("Not enough weight drops in this degree range")
        raise ArithmeticError("No unit in this degree range")

    needed = targets.copy()
    for i in reversed(range(len(rows))):
        if i in needed:
            _, src, _, used, _ = history[i]
            if src >= 0:
                needed.add(src)
            needed.update(used)
    records = []
    expansion = {}
    for i in sorted(needed):
        degree, src, var, used, scale = history[i]
        if src < 0:
            p = {(-src-1, 0, 0): 1}
        else:
            p = {(j, w+weights[var], word+(1 << (8*var))): a
                 for (j, w, word), a in expansion[src].items()}
        for j, a in used.items():
            combine(p, -a, expansion[j])
        p = {k: a*scale % prime for k, a in p.items() if a % prime}
        if degree > max(rows[i])[0]:
            records.append((degree, p))
            p = {(len(polys), 0, 0): 1}
            polys.append(rows[i])
        expansion[i] = p

    def homogenize(key, w):
        d, rem = divmod(w-key[0], period)
        assert d >= 0 and rem == 0
        return codes[key] * last**d

    degrees = [max(f)[0] for f in polys]
    full = [{homogenize(m, d): a for m, a in f.items()}
            for d, f in zip(degrees, polys)]
    for p, q in zip(inputs, full):
        assert {m: a % prime for m, a in p.items() if a % prime} == q
    steps = []
    for t, (degree, expr) in enumerate(records, len(inputs)):
        k = homogenize((0, 0), degree-degrees[t])
        proof = sorted((j, homogenize((w, word), degree-degrees[j]), c)
                       for (j, w, word), c in expr.items())
        total = {m*k: -a for m, a in full[t].items()}
        for j, v, c in proof:
            combine(total, c, {v*m: a for m, a in full[j].items()})
        assert all(a % prime == 0 for a in total.values())
        steps.append((k, full[t], proof))
    if drops is None:
        assert full[-1] == {1: 1}
    else:
        assert len(steps) == drops
    return steps


def chunks(xs, n):
    return [xs[i:i+n] for i in range(0, len(xs), n)]


def lean_cancellations(inputs, steps, prime, module, source='system', conclusion='invalid'):
    """Emit the same cancellation statements, splitting only large grouped sums."""
    sizes = list(map(len, inputs))
    m = len(inputs)
    x = steps[0][0]
    assert all(k == x for k, _, _ in steps)
    prev, proof = source, 'h'
    imports, out = '', ''
    for i, (_, row, sol) in enumerate(steps, 1):
        # The Lean database prepends each new row, while search appends it.
        j = i-1
        terms = [(j+t if t < m else j+m-1-t, mono, a) for t, mono, a in sol]
        cert = chunks(chunks(terms, 7), 7)
        cuts = grouped_cuts(sizes, cert, 14000)
        check = '  decide +kernel'
        if cuts:
            imports = f'meta import {module}\nimport J2.Check.GroupedCheck\n'
            check = f'  unfold modCancel\n  verify_grouped {prev} terms{i} {literal(cuts)}'
        out += f"""def row{i} : Check.Sum := {literal(row)}

def db{i} := row{i}::{prev}

def terms{i} : Groups := {lean_list(cert)}

theorem check{i} : modCancel {prime} {x} {prev} row{i} terms{i} = true := by
{check}

theorem step{i} (hx : value σ {x} ≠ 0) (h : Zeroes σ {source}) : Zeroes σ db{i} :=
  Zeroes.cancel {proof} hx check{i}

"""
        sizes.insert(0, len(row))
        prev, proof = f'db{i}', f'(step{i} hx h)'
    if conclusion is None:
        return imports, out
    out += f"""theorem {conclusion} (hx : value σ {x} ≠ 0) (h : Zeroes σ {source}) : False :=
  Zeroes.impossible {proof}

"""
    return imports, out
