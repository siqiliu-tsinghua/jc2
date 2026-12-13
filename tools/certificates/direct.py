"""Exact weighted rows of the direct triple in §§2.1, 3.5.

This is a search tool only. Direct.Slots reconstructs each differential
equation in Lean from the two polynomials.
"""
from math import gcd
from chart147 import Elimination, PRIMES
from extension147 import Macaulay


def slot(i, j):
    return PRIMES[32*i+j]


class Chart:
    def __init__(self, k):
        r, s = 2*k+1, 3*k+1
        self.k = k
        self.r = 2  # degree of the relation
        f = 12*r*r, 12*r*(k+1), (k+1)*(3*k+2)
        h = gcd(*f)
        G = self.G = slot(1, r)
        self.relation = (G*G, f[0]//h, {1: -f[2]//h, G:f[1]//h})
        rows = self.rows = {(0,0):[(G,G,f[0]),(G,1,-f[1]),(1,1,f[2])]}
        a,b,c,d,e = [{j:slot(i,j) for j in range(n+1)}
                     for i,n in enumerate([k+1,r,k+1,r,s])]
        a[k+1] = 1
        c[0] = a[0]
        del a[1], c[1]
        self.free = {a[j]:k+1-j for j in range(k,1,-1)} | {a[0]:k+1}

        def mix(p,q,j,u):
            return [(x,q[j-i+1],u*(j-i+1)) for i,x in p.items() if i <= j and j-i+1 in q]
        for j in range(2, k+2):
            rows[1,j] = [(c[j],1,2*j-2),(a[j],1,1-3*j)]
        for j in range(1,r+1):
            rows[2,j] = [(d[j],1,2*j-1),(b[j],1,-3*j)] + mix(c,a,j,-2) + mix(a,c,j,1)
        for j in range(1,s+1):
            rows[3,j] = [(e[j],1,2*j)] + mix(c,b,j,-2) + mix(d,a,j,-1) + mix(a,d,j,1)
        for j in range(1,4*k+1):
            rows[4,j] = mix(d,b,j,1) + mix(a,e,j,-1)


class Direct(Elimination):
    def __init__(self, k):
        self.c = Chart(k)
        self.steps, self.db, self.conditions = [], [], []
        self.free = self.c.free
        self.law = None

    def construct(self):
        k = self.c.k
        r,s = 2*k+1,3*k+1
        self.step([(0,0)]+[(1,j) for j in range(2,k+2)],
                  [slot(2,j) for j in range(2,k+2)]+[self.c.G**2])
        for w in range(r+1):
            keys = [(3,s-w)]
            targets = [slot(3,r-w),slot(4,s-w)]
            if w < r:
                keys.append((2,r-w))
                if w:
                    targets.append(slot(1,r-w))
            if w:
                keys.append((4,4*k+1-w))
            assert not self.step(keys,targets)
        assert not self.step([(3,j) for j in range(1,k)],[slot(4,j) for j in range(1,k)])
        self.step([(4,j) for j in range(1,2*k)], [0], collect=True)
        assert len(self.conditions) == 2*k-1
        return self

    def matrix(self):
        m = Macaulay(self)
        m.period = 1000
        return m


if __name__ == '__main__':
    for k in [3,4,5]:
        x = Direct(k).construct()
        m = x.matrix()
        print(k,m.degrees,[len(p) for p in m.eq])
        print('N,C',[(v,len(p)) for v,_,p in x.db if v in [slot(3,0),slot(1,1)]])
        if k == 3:
            for t in range(12,17):
                for z in (slot(0,3)**t,slot(0,2)**(t//2) if t%2==0 else 1):
                    if z!=1:
                        print(t,z, bool(m.solve(t,z,verbose=True)))
