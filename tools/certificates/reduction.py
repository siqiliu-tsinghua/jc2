"""Suggest exact polynomial reductions for J2.Check.Arithmetic.

Only the generated sparse identities are used by the Lean development.
All linear algebra and monomial orders here can be changed independently.
"""
from functools import cache
from math import prod, lcm, gcd
from flint import fmpq as Q
from linear import combine, clear, product, literal, lean_list
from macaulay import monomials

PRIMES = (2,3,5,7,11,13,17,19,23,29,31)

def code(indices):
    return prod(p**i for p, i in zip(PRIMES, indices))

def factors(m, n):
    for p in PRIMES[:n]:
        k = 0
        while m % p == 0:
            m //= p
            k += 1
        yield k
    assert m == 1

def scaled(p, a):
    return {m:a*v for m,v in p.items() if a*v}

def shift(p, a):
    return {m*a:v for m,v in p.items()}

def sumof(p, q, scale=1):
    out = p.copy()
    combine(out,scale,q)
    return out

def integral(p):
    d, s = clear(p)
    g = gcd(*s.values())
    return {m:a//g for m,a in s.items()}

def sparse(expr, xs):
    from sympy import Poly
    return {code(mon):Q(int(a.p),int(a.q)) for mon,a in Poly(expr,*xs).terms() if a}

def lean_combo(c):
    d, p = clear(c)
    return d, [(j,m,a) for (j,m),a in sorted(p.items())]

class Tableau:
    def __init__(self, weights):
        self.weights = tuple(weights)
        self.rows = {}
    @cache
    def key(self, m):
        v = tuple(factors(m,len(self.weights)))
        return sum(x*y for x,y in zip(v,self.weights)),v
    def reduce(self, row, aux=None):
        f,c = row.copy(), ({} if aux is None else aux.copy())
        rest = {}
        while f:
            m = max(f,key=self.key)
            if m not in self.rows:
                rest[m] = f.pop(m)
                continue
            g,h = self.rows[m]
            a = f[m]
            combine(f,-a,g)
            combine(c,-a,h)
        return rest, c
    def insert(self,row,aux):
        f,c = self.reduce(row,aux)
        if f:
            m = max(f,key=self.key)
            a = Q(1)/f[m]
            self.rows[m] = scaled(f,a), scaled(c,a)
        return f,c
    def through(self, cut, period=1):
        for i in range(cut+1):
            if (cut-i)%period == 0:
                for v in monomials(i,self.weights):
                    yield code(v)
    def load(self, polys, cut, period=1):
        for i,p in enumerate(polys):
            if not p:
                continue
            d = max(self.key(m)[0] for m in p)
            for m in self.through(cut-d,period):
                self.insert(shift(p,m),{(i,m):1})

class Basis(Tableau):
    """Relations valid after cancelling a nonzero monomial."""
    def __init__(self,polys,weights,cut,saturate=1,period=1):
        super().__init__(weights)
        T = Tableau(weights)
        T.load(polys,cut,period)
        probes = Tableau(weights)
        self.polys = []
        self.certs = []
        self.standard = []
        self.saturate = saturate
        for m in self.through(cut-self.key(saturate)[0],period):
            if any(m%u==0 for u in self.rows):
                continue
            # Reductions in the original equations, then in the
            # span of earlier standard monomials.
            f,c = T.reduce({m*saturate:1})
            f,c = probes.insert(f, sumof(c,{(-1,m):1}))
            if f:
                self.standard.append(m)
                continue
            p = {j:v for (i,j),v in c.items() if i==-1}
            h = {k:-v for k,v in c.items() if k[0]!=-1}
            d,rel = clear(p)
            i = len(self.polys)
            self.polys.append(rel)
            self.certs.append(lean_combo(scaled(h,d)))
            self.rows[m] = p, {(i,1):Q(1,d)}
        self.source = polys
    @cache
    def unit(self,m):
        for u,(p,c) in self.rows.items():
            if m%u:
                continue
            t=m//u
            f,h={},{(i,k*t):v for (i,k),v in c.items()}
            for j,b in p.items():
                if j==u:
                    continue
                g,q = self.unit(j*t)
                combine(f,-b,g)
                combine(h,-b,q)
            return f,h
        return {m:Q(1)},{}
    def normal(self,p):
        g,h={},{}
        for m,v in p.items():
            f,c=self.unit(m)
            combine(g,v,f)
            combine(h,v,c)
        return g,h
    def inverse(self,p):
        T = Tableau(self.weights)
        for m in self.standard:
            T.insert(self.normal(shift(p,m))[0],{m:1})
        f,c=T.reduce({1:1})
        assert not f, (f,p)
        return scaled(c,-1)
    def verify(self):
        for p, (d,c) in zip(self.polys,self.certs):
            f = scaled(shift(p,self.saturate),-d)
            for i,m,a in c:
                combine(f,a,shift(self.source[i],m))
            assert not f,f
        for m in self.standard:
            for p in PRIMES[:len(self.weights)]:
                assert all(k in self.standard for k in self.unit(m*p)[0]),(m,p)
        return self
