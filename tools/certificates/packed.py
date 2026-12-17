"""Suggest packed modular elimination certificates.

All normal forms are computed over F_p[z]/(H). For verification we
replay the combinations over F_p[z] and supply the exact quotient by H.
Lean checks the result without assuming H irreducible or square-free.
"""
from linear import literal, lean_list, split_check


def encode(f):
    assert len(f) <= 64 and all(int(x)<64 for x in f)
    return sum(int(x) << (6*i) for i,x in enumerate(f))


def codes(f):
    return [(k,encode(v)) for k,v in sorted(f.items()) if v]


def merge(r,a,s,mod=None,shift=1):
    for m,t in s.items():
        x = r.get(m*shift,0) + a*t
        if mod is not None:
            x %= mod
        if x:
            r[m*shift] = x
        else:
            r.pop(m*shift,None)
    return r


def mul(r,s):
    z = {}
    for m,t in r.items():
        merge(z,t,s,shift=m)
    return z


class Space:
    """Use only pivots invertible on all components."""
    def __init__(self,H):
        self.H = H
        self.one = H**0
        self.basis = {}

    def reduce(self,f,c=None):
        f = {k:t%self.H for k,t in f.items() if t%self.H}
        c = {} if c is None else dict(c)
        for m,(g,k) in self.basis.items():
            a = f.get(m,0)
            if a:
                merge(f,-a,g,self.H)
                merge(c,-a,k,self.H)
        return f,c

    def insert(self,f,c,order=None):
        f,c = self.reduce(f,c)
        for m in sorted(f) if order is None else order:
            if m not in f:
                continue
            d,t,_ = f[m].xgcd(self.H)
            if d == self.one:
                self.basis[m] = merge({},t,f,self.H), merge({},t,c,self.H)
                return m

    def solve(self,x):
        return self.reduce({x:self.one})


class Stage:
    def __init__(self,H,rows):
        self.H = H
        self.one = H**0
        self.keys = list(rows)
        self.rows = list(rows.values())
        self.fresh = []
        self.cert = []

    def prove(self,x,r,co):
        # The checker tests x - r + sum(multiplier * row) + quotient * H.
        total = {x:self.one} if x else {}
        merge(total,-1,r)
        factors = []
        for idx,t in sorted(co.items()):
            i,m = idx if isinstance(idx,tuple) else (idx,1)
            merge(total,t,self.rows[i],shift=m)
            factors.append((i,m,encode(t)))
        assert all(not v%self.H for v in total.values())
        self.fresh.append((x,codes(r)))
        self.cert.append((factors,codes({k:-(v//self.H) for k,v in total.items()})))

    def solve(self,variables,db,relations=0,eliminate=()):
        space,tail = Space(self.H),Space(self.H)
        for it in [range(len(self.rows)),reversed(range(len(self.rows)))]:
            for i in it:
                space.insert(self.rows[i],{i:self.one},variables)
        assert not set(variables)-space.basis.keys(),set(variables)-space.basis.keys()
        res = []
        for t in space.basis:
            f,co = space.solve(t)
            if t in eliminate:
                merge(f,-1,{t:self.one})
                self.prove(0,f,co)
                res.append(f)
            else:
                self.prove(t,f,co)
                db[t] = f
        if relations:
            for i,row in enumerate(self.rows):
                tail.insert(*space.reduce(row,{i:self.one}))
            assert len(tail.basis) >= relations
            for f,co in list(tail.basis.values())[:relations]:
                self.prove(0,f,co)
                res.append(f)
        return res

    def lean(self,tag,prev,system,prime=37,*,width=None):
        check = f"Packed.stage {prime} key relation {system} {prev} {tag}Rows"
        proof = '  decide +kernel'
        if width is not None and width < len(self.fresh):
            proof = "  unfold Packed.stage\n" + split_check("Packed.batch_split", len(self.fresh), width)
        return f"""
def {tag}Rows : List (ℕ × ℕ) := {literal(self.keys)}

def {tag}Fresh : Database := {lean_list(self.fresh)}

def {tag}Cert : List Witness := {lean_list(self.cert)}

theorem {tag}Ok : {check} {tag}Fresh {tag}Cert = true := by
{proof}

def {tag} := {tag}Fresh ++ {prev}
"""
