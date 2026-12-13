"""Rational Macaulay search, with the quadratic or cubic relation expanded."""
from math import prod
from fractions import Fraction
import flint
from macaulay import monomials, pivots
from linear import clear, combine
from chart147 import Reduction, primitive


class Macaulay:
    def __init__(self, x):
        self.x = x
        self.rule = x.c.relation
        self.red = Reduction(self.rule)
        self.G = x.c.G
        self.factors = tuple(x.free)
        self.weights = tuple(x.free.values())
        self.period = 10 if x.c.r == 2 else 4
        self.eq = x.conditions
        self.degrees = []
        for q in self.eq:
            degrees = {self.weight(m) for m in q}
            assert len({k%self.period for k in degrees}) == 1
            self.degrees.append(max(degrees))

    def weight(self,m):
        t = 0
        for x,w in zip((*self.factors,self.G),(*self.weights,0)):
            while m%x == 0:
                m //= x
                t += w
        assert m == 1
        return t

    def mons(self,h):
        for k in range(h,-1,-self.period):
            for z in monomials(k,self.weights):
                yield prod(x**a for x,a in zip(self.factors,z))

    def solve(self,cut,target=1,mode=0,verbose=False):
        """Select independent rows using modular pivots, solve and verify over Q."""
        r = self.x.c.r
        idx = {m:i for i,m in enumerate(self.mons(cut))}
        assert target in idx
        rows, labels = [], []
        small = []
        G = self.G
        n = len(idx)*r
        for i,t in enumerate(self.degrees):
            if cut<t:
                continue
            p = self.eq[i]
            for j in range(r):
                k,q = primitive(self.red.rem({m*G**j:a for m,a in p.items()}))
                for f in self.mons(cut-t):
                    row = [0]*n
                    for m,a in q.items():
                        g=0
                        while m%G==0:
                            g+=1
                            m//=G
                        row[r*idx[m*f]+g] = a
                    labels.append((i,f*G**j,k))
                    rows.append(row)
                    size = max(abs(v).bit_length() for v in q.values())
                    small.append([(len(p),j,i),(size,len(p),i),(i,j),
                                  (len(p)+size,j,i),(t,-i,j),(-i,j)][mode])

        order = sorted(range(len(rows)),key=small.__getitem__)
        p = 65521
        A = flint.nmod_mat([rows[i] for i in order],p)
        rr = [order[i] for i in pivots(A.transpose())]
        cc = pivots(flint.nmod_mat([rows[i] for i in rr],p))
        if verbose:
            print('matrix',len(rows),'x',n,'basis',len(rr),flush=True)
        t = r*idx[target]
        if t not in cc: return
        M = flint.fmpz_mat([[rows[i][j] for i in rr] for j in cc])
        sol = M.solve(flint.fmpz_mat([[int(j==t)] for j in cc]))
        coeff = {}
        for i,b in zip(rr,sol.entries()):
            if b:
                j,m,k = labels[i]
                coeff[j,m] = Fraction(int(b.numerator),int(b.denominator))/k
        den,w = clear(coeff)
        out = {target:-den}
        for (j,m),a in w.items():
            combine(out,a,{m*v:b for v,b in self.eq[j].items()})
        if self.red.rem(out):
            return
        if verbose:
            print('terms',len(w),'work',sum(len(self.eq[j]) for (j,m) in w),
                  'digits',len(str(den)),'quasi',len(out),flush=True)
        ids = sorted({i for i,m in w})
        original = [self.x.db.index((0,1,self.eq[i])) for i in ids]
        z = (-den,[(ids.index(i),m,a) for (i,m),a in sorted(w.items())])
        return original,z
