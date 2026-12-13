"""Finite equations for the five-fourths split in the (96,144) case."""
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd
from linear import combine, clear, expand, prime_labels

PRIMES = prime_labels()
P = [[PRIMES[i*10+j] for j in range(10)] for i in range(3)]
Q = [[PRIMES[30+i*10+j] for j in range(10)] for i in range(4)]


def terms(e, labels, scale, first):
    for i in range(e+1):
        for j in range(2*e+i+1):
            if i == 0:
                yield i, j, 1, first[j]
            elif j == 2*e+i:
                yield i, j, 1, scale*comb(e,i)
            elif not (e == 3 and (i,j) == (1,4)):
                yield i, j, labels[i][j], scale


def system():
    rows = defaultdict(lambda: defaultdict(list))
    for i,j,x,u in terms(2,P,36,[0,2,15,36,36]):
        for k,l,y,v in terms(3,Q,576,[0,1,30,192,576,864,576]):
            a = u*v*((2-i)*l-(3-k)*j)
            if j+l > 1 and i+k and a:
                rows[i+k][i+k,j+l].append((x,y,a))
    return rows


def eliminate(polys, priority):
    """Eliminate only the specified indeterminates, leaving other terms intact."""
    work = [p.copy() for p in polys]
    solved = {}
    for x in priority:
        i = next((i for i,p in enumerate(work) if p.get(x)), None)
        if i is None:
            continue
        r = work.pop(i)
        pivot = Fraction(r.pop(x))
        result = {m:-a/pivot for m,a in r.items()}
        solved[x] = result
        for p in work+list(solved.values()):
            if x in p:
                combine(p, p.pop(x), result)
    fresh = [(x, *clear(p)) for x,p in solved.items()]
    for p in work:
        if not p:
            continue
        q = clear(p)[1]
        g = gcd(*q.values())
        fresh.append((0, 1, {x:a//g for x,a in q.items()}))
    return fresh


def compute(db=()):
    rows = system()
    params = [P[1][0], Q[1][5], Q[1][6], Q[2][0], Q[2][5], Q[2][6], Q[2][7]]
    exclude = params + [x for x,_,_ in db]
    known = list(db)
    for k in range(1,5):
        slot = (P[k] if k <= 2 else []) + (Q[k] if k <= 3 else [])
        vs = [x for x in slot if x not in exclude]
        polynomials = [expand(known,p)[1] for _, p in sorted(rows[k].items(),reverse=True)]
        fresh = eliminate(polynomials,vs)
        known = fresh+known
        yield k, rows[k], fresh


