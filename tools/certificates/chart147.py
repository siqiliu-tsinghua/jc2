"""Candidate rows for the two septic branches.

Keys (i,j) refer to OneFortySeven.system, which computes the rows again in
Lean from the frame. All multipliers are cleared to integers before replay.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, gcd
from linear import clear, combine, expand, form, prime_labels

PRIMES = prime_labels()
D, M, J, U, V, W = PRIMES[:6]


def slot(e, i, j):
    return PRIMES[(440 if e == 7 else 10) + 43*i+j]


class Chart:
    def __init__(self, r, v):
        assert r in (2, 3) and v in (0, 1)
        a, k = 7-r, r+2
        self.r, self.a, self.k = r, a, k
        self.v = v
        self.rows = rows = defaultdict(list)
        self.coords = {}
        self.order = {}
        self.modulus = M if r == 2 else slot(r, 8, 1)
        self.G = self.modulus
        G = self.G
        self.relation = ((G**2, 2, {G:-1, 1:-2}) if r == 2 else
                         (G**3, 162, {G**2:162, G:-45, 1:4}))

        def put(key, x, y, c):
            if x and y and c:
                rows[key].append((x, y, c))

        def grid(e):
            points = {}
            for i in range(3*e+1):
                for j in range(6*e-i+1):
                    n = 7*i+a*j-20*e
                    if n >= 0:
                        m = slot(e, i, j)
                        self.coords[m] = e, i, j
                        self.order[m] = n
                        points[i, j] = m
            return points

        self.P, self.Q = P, Q = grid(r), grid(7)
        for (x, y), p in P.items():
            for (u, w), q in Q.items():
                put((x+u,y+w), p, q, (3*r-x)*w-y*(21-u))
        put((3*r+19, 1), J, 1, -1)

        for j in range(6*r+1):
            for i, h in enumerate([U,V,W]):
                put((31, j), h, P.get((0,j+1-i)), 3*r*i-(j+1-i))
            put((31, j), P.get((1, j)), 1, -r)

        for e, A, off, edge in [(r,P,36,32), (7,Q,60,33)]:
            for n in range((6-k)*e+1):
                put((edge, n), A[0,n+k*e], 1, -1)
                for i in range(n+1):
                    put((edge, n), M**i, 1, comb(e, i)*comb(e,n-i))
            for l in range(1, 3*e+1):
                for j in range(l):
                    for i in range(j, 3*e+1):
                        put((off+l,j), A.get((3*e-i,i+l)), D**(i-j), comb(i,j))

        rows[34,0] = [(M,M,2),(M,1,1),(1,1,2)] if r == 2 else [(M,1,1)]
        for j in range(1,7//r+1):
            put((35,j), Q[21-3*r*j,j*r*k], 1, 1)
        self.T = P[a,r*k-7]
        put((36,0), self.T, 1, 1)
        put((36,0), 1, 1, -v)

    def jac(self, n):
        """All candidate positions on the n-th layer of y times the bracket."""
        for i, j in self.rows:
            if i < 31 and 7*i+self.a*j == 20*(self.r+7)+n:
                yield (i, j)

    def moment(self, n):
        for i, j in self.rows:
            if i <= 36:
                continue
            e, l = (self.r,i-36) if i <= 60 else (7,i-60)
            if e-self.r*j+self.a*l == n:
                yield i, j

    def cut(self, n):
        for x, m in self.order.items():
            if m == n:
                yield x

    def pretty(self, x):
        if x not in self.coords:
            return dict(zip(PRIMES,['d','mother','J','u','v','w'])).get(x, str(x))
        e, i, j = self.coords[x]
        return ('p' if e == self.r else 'q') + f'({i},{j})'


def primitive(p):
    den, q = clear(p)
    fac = gcd(*q.values())
    return F(fac, den), {m:v//fac for m,v in q.items()}


class Reduction:
    """Sparse linear arithmetic over Q[G]/(f). No irreducibility is needed.

    A nonzero pivot is inverted by finding an explicit polynomial multiplier.
    The output still has to pass the independent identity tests in Lean.
    """
    def __init__(self, rel):
        self.rel = rel
        self.rewrite = {m:F(a, rel[1]) for m,a in rel[2].items()}

    def rem(self, p):
        out = p.copy()
        x = self.rel[0]
        for m in sorted((m for m in out if m % x == 0),reverse=True):
            if m in out:
                a = out.pop(m)
                combine(out,a,{m//x*t:b for t,b in self.rewrite.items()})
        if any(m % x == 0 for m in out):
            return self.rem(out)
        return out



class Echelon:
    """Rational echelon reduction after separating the first r powers of G."""
    def __init__(self, c, db, keys, targets, use_field=True):
        self.chart = c
        self.db = db
        self.lines, self.rows = [], []
        self.rr = Reduction(c.relation) if use_field else None
        self.deg = c.r if use_field else 1
        self.G = c.G
        self.basis = {}
        self.targets = targets
        self.residual = []
        for key in keys:
            d, p = expand(db, c.rows[key])
            if not p:
                continue
            index = len(self.lines)
            self.lines.append((*key,d))
            self.rows.append(p)
            for k in range(self.deg):
                z = self.G**k
                pol = {m*z:a for m,a in p.items()}
                pol = self.rr.rem(pol) if self.rr else pol
                aux = {(index,z):1}
                self.reduce(pol,aux)
                if not pol:
                    continue
                m = min(pol,key=self.priority)
                if self.priority(m)[0]==999999 and self.targets:
                    if not k:
                        self.residual.append((pol,aux))
                    continue
                coef = F(1,pol[m])
                self.basis[m] = ({t:a*coef for t,a in pol.items()},
                                 {t:a*coef for t,a in aux.items()})


    def priority(self, m):
        g, e = self.G, 0
        while e+1 < self.deg and m % g == 0:
            m //= g
            e += 1
        return self.targets.get(m,999999),m,e

    def reduce(self, pol, aux):
        for m,(p,w) in self.basis.items():
            if m in pol:
                a = -pol[m]
                combine(pol,a,p)
                combine(aux,a,w)

    def proof(self, f):
        pol, aux = form(f), {}
        self.reduce(pol,aux)
        assert not pol, (f,pol)
        d, terms = clear(aux)
        return d, [(i,m,-a) for (i,m),a in sorted(terms.items())]

    def consequences(self):
        for m in self.targets:
            if m not in self.basis:
                continue
            pol, aux = {m:1}, {}
            self.reduce(pol,aux)
            d, p = clear(pol)
            yield (m,d,p)

class Elimination:
    def __init__(self, r, v=1):
        self.c = Chart(r,v)
        self.steps = []
        self.db = []
        self.free = {D:r,U:r}
        self.conditions = []
        self.law = None

    def step(self, keys, target, more=None, collect=False):
        c = self.c
        table = Echelon(c,self.db,keys,{m:i for i,m in enumerate(target)}, self.law is not None)
        fresh = list(table.consequences())
        certs = [table.proof(f) for f in fresh]
        if more:
            for f in more:
                certs.append(table.proof(f))
                fresh.append(f)
        if collect:
            for pol, aux in table.residual:
                scale, q = primitive(pol)
                f = (0,1,q)
                if f in self.db or f in fresh:
                    continue
                d, t = clear({k:a/scale for k,a in aux.items()})
                certs.append((d,[(i,m,a) for (i,m),a in sorted(t.items())]))
                fresh.append(f)
                self.conditions.append(q)
        self.commit(fresh,table.lines,certs)
        return [m for m in target if m not in table.basis]

    def commit(self,fresh,lines,certs):
        if not fresh:
            return
        used = sorted({i for _,ts in certs for i,_,_ in ts})
        lines = [lines[i] for i in used]
        certs = [(d,[(used.index(i),m,a) for i,m,a in ts]) for d,ts in certs]
        assert len(fresh)==len(certs)
        rows = []
        for i,j,d in lines:
            d0, p = expand(self.db, self.c.rows[i,j])
            assert d0==d
            rows.append(p)
        for f,(d,ts) in zip(fresh,certs):
            assert d
            out = {}
            for i,m,a in ts:
                combine(out, a, {m*k:v for k,v in rows[i].items()})
            combine(out,-d,form(f))
            if self.law is not None:
                assert self.db[self.law]==self.c.relation
                out = Reduction(self.c.relation).rem(out)
            assert not out, (f,out)
        self.steps.append((self.law,lines,fresh,certs))
        self.db = fresh + self.db
        if self.c.relation in self.db:
            self.law = self.db.index(self.c.relation)

    def inputs(self):
        c = self.c
        r, a, k = c.r, c.a, c.k
        jmax = 7//r
        keys = [(32,0),(33,0),(36,0)]+[(35,j) for j in range(1,jmax+1)]
        xs = [c.P[0,k*r],c.Q[0,k*7],c.T] + [c.Q[21-3*r*j,r*k*j] for j in range(1,jmax+1)]
        assert not self.step(keys,xs)
        if r==3:
            self.commit([(M**i,1,{}) for i in range(1,8)],[(34,0,1)],
                       [(-1,[(0,M**i,1)]) for i in range(7)])
        elif c.v:
            self.step([(34,0)],[],[c.relation])
        for j in range(1,k+1):
            if c.v or (r==3 and j%2):
                assert not self.step([(j*a,(r+7)*k-7*j)],[c.Q[j*a,7*(k-j)]])
        if not c.v:
            assert not self.step([(3*r+19,1)],[J])
            return
        if r==3:
            self.step([(24,8)],[],[c.relation])

    def columns(self):
        c = self.c
        r,a,k = c.r,c.a,c.k
        keys = [(off,j) for off,e in [(32,r),(33,7)] for j in range(1,e*(6-k)+1)]
        assert not self.step(keys,[c.rows[key][0][0] for key in keys])
        # P_1 has degree below 6r, and its coefficient at 6r-1 is
        # controlled by the multiplicity of the diagonal root.
        keys = [(31,6*r),(31,6*r-1),(36+3*r,3*r-1)]
        assert not self.step(keys,[V,W,c.P[1,6*r-1]])
        assert not self.step([(31,j) for j in range(k*r-1,6*r-1)],
                             [c.P[1,j] for j in range(k*r-1,6*r-1)])

    def layers(self, limit, verbose=False):
        c = self.c
        for n in range(1,limit+1):
            keys = [*c.jac(n),*c.moment(n)]
            known = {x for x,_,_ in self.db}
            # Only the pure powers x^(3e) are absent from all source rows.
            xs = [x for x in c.cut(n) if x not in known and
                  c.coords[x][1:] != (3*c.coords[x][0],0)]
            xs.sort(key=lambda x:(c.coords[x][0],-c.coords[x][1]))
            before = len(self.db)
            free = self.step(keys,xs,collect=True)
            for x in free:
                self.free[x] = n
            if verbose:
                f = self.db[:len(self.db)-before]
                print(n,len(f),sum(len(q) for _,_,q in f),[c.pretty(x) for x in free],
                      [len(q) for x,_,q in f if not x])

    def construct(self,limit,verbose=False):
        self.inputs()
        if self.c.v:
            self.columns()
            self.layers(limit,verbose)
        return self

    def restrict(self, ids):
        """Keep exactly the dependencies of the final combination."""
        need = set(ids)
        if self.law is not None:
            need.add(self.law)
        rewrite = []
        start = 0
        for law, rows, facts, certs in reversed(self.steps):
            prev = start+len(facts)
            keep = [i for i in range(len(facts)) if start+i in need]
            if keep:
                if law is not None:
                    need.add(prev+law)
                used = sorted({a for i in keep for a,m,b in certs[i][1]})
                known = {x:k for k in reversed(range(prev,len(self.db)))
                         for x in [self.db[k][0]] if x}
                for i in used:
                    u,v,_ = rows[i]
                    for x,y,a in self.c.rows[u,v]:
                        for z in (x,y):
                            if z in known:
                                need.add(known[z])
                rewrite.append(([facts[i] for i in keep],[rows[i] for i in used],
                                [(certs[i][0],[(used.index(a),m,v)
                                for a,m,v in certs[i][1]]) for i in keep]))
            else:
                rewrite.append(([],[],[]))
            start = prev
        selected = [self.db[i] for i in ids]
        self.db, self.steps, self.law = [], [], None
        for fresh,rows,certs in reversed(rewrite):
            if fresh:
                self.commit(fresh,rows,certs)
            else:
                self.steps.append((None,[],[],[]))
        return [self.db.index(f) for f in selected]
