"""Suggest weighted power memberships checked by J2.Check.modPower."""
from math import prod

from flint import nmod_mat

from linear import combine
from macaulay import monomials


def weight_of(m, weights):
    total = 0
    for x, w in weights.items():
        while m % x == 0:
            total += w
            m //= x
    assert m == 1
    return total


def labels(vs, weights, n):
    if n < 0:
        return []
    return [prod(x**a for x, a in zip(vs, ns))
            for ns in monomials(n, tuple(weights[x] for x in vs))]


def power_combo(polys, vs, weights, p, n):
    """Solve simultaneously for all pure powers of weight n, keeping the cheapest."""
    ms = labels(vs, weights, n)
    # Sparse equations are used first so they tend to provide more pivot columns.
    spec = []
    for j, f in sorted(enumerate(polys), key=lambda t: len(t[1])):
        if not f:
            continue
        w = weight_of(next(iter(f)), weights)
        for m in labels(vs, weights, n-w):
            spec.append((j, m))
    targets = [x for x in vs if n % weights[x] == 0]
    k = len(spec)
    if k == 0 or not targets:
        return None
    a = nmod_mat(len(ms), k + len(targets), p)
    ind = {m: i for i, m in enumerate(ms)}
    for i, (j, m) in enumerate(spec):
        for t, b in polys[j].items():
            a[ind[t*m], i] = b
    for i, x in enumerate(targets):
        a[ind[x**(n//weights[x])], k+i] = p-1

    b, rank = a.rref()
    piv = []
    col = 0
    for i in range(rank):
        while not b[i, col]:
            col += 1
        if col >= k:
            break
        piv.append(col)
        col += 1
    found = []
    for j, x in enumerate(targets):
        if any(b[i, k+j] for i in range(len(piv), rank)):
            continue
        c = [(*spec[t], int(b[i, k+j])) for i, t in enumerate(piv) if b[i, k+j]]
        f = {x**(n//weights[x]): 1}
        cost = 0
        for t, m, h in c:
            cost += len(polys[t])
            combine(f, h, {z*m: y for z, y in polys[t].items()})
        assert all(not v % p for v in f.values())
        found.append((cost, len(c), x, c))
    return min(found) if found else None


def groups(c):
    """Balance the three list nesting levels used by Check.Groups."""
    n = int(len(c)**(1/3) + 1)
    def chunks(seq):
        return [seq[i:i+n] for i in range(0, len(seq), n)]
    return chunks(chunks(c))
