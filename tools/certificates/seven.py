"""Exact equations for the three lowest layers at (99,165).

The local bracket yields all homogeneous equations except at (22,1).
The other two families express the two polynomial quotients modulo X^6
and X^9. Names and coordinates are mirrored in Lean's SevenRows.
"""
import reduction as red
from reduction import Basis, Tableau, Q, shift, scaled, sumof, integral, lean_combo
from linear import prime_labels, expand, form, combine, clear, product, literal, lean_list
from math import prod

labels = prime_labels()
offset = {42: 0, 70: 48, 26: 96, 40: 144}
def tag(h, i, l=0):
    return labels[offset[h]+16*l+i]
def P(i,l=0): return tag(42,i,l)
def V(i,l=0): return tag(70,i,l)
def A(i,l=0): return tag(26,i,l)
def B(i,l=0): return tag(40,i,l)

b,c,d = (P(4),P(6),P(8))
weights=(2,3,4)

def pair(h,k,i,l,scale=1,bracket=False):
    for u in range(l+1):
        for r in range(i+1):
            s=i-r
            a=h+u-5*r
            v=k+l-u-5*s
            if a<0 or v<0 or a%2 or v%2:
                continue
            e=((9-r)*(v//2)-(a//2)*(15-s)) if bracket else scale
            if e:
                yield tag(h,r,u),tag(k,s,l-u),e

def rows(l):
    for i in range(l%2, (112+l)//5+1, 2):
        j=(112+l-5*i)//2
        if (i,j)!=(22,1):
            yield (i,j), list(pair(42,70,i,l,bracket=True))
    for i in range(l%2,6,2):
        j=(96+l-5*i)//2
        yield (i,j), [*pair(42,42,i,l), *pair(70,26,i,l,-1)]
    for i in range(l%2,9,2):
        j=(82+l-5*i)//2
        yield (i,j), [(V(i,l),1,1), *pair(42,40,i,l,-1)]

def seed(unit):
    return [(P(0),1,{1:1}),(V(0),1,{1:1}),(P(2),1,({1:1} if unit else {}))]

def initial(unit):
    db=seed(unit)
    proof=[]
    for (i,j), terms in rows(0):
        D,p=expand(db,terms)
        v=5*i+2*j
        slot={112:V,96:A,82:B}[v](i)
        if v==112 and i==0: continue
        if v==112 and i>14:
            f=(0,1,integral(p))
        else:
            a=p.pop(slot)
            f=(slot, *clear(scaled(p,-Q(1)/a)))
        poly=expand(db,terms)[1]
        r=form(f)
        ratio=Q(r[next(iter(r))],poly[next(iter(r))])
        assert scaled(poly,ratio)==r
        proof.append(((i,j,D),f,lean_combo({(0,1):ratio})))
        db=[f]+db
    return db,proof

def split(poly):
    """Group by the layer variables, with coefficients in the corner algebra."""
    out={}
    for m,v in poly.items():
        r=m
        for x in (b,c,d):
            while r%x==0: r//=x
        out.setdefault(r,{})[m//r]=v
    return out

def normal(T,poly):
    p,c={},{}
    for x,f in split(poly).items():
        a,r=T.normal(f)
        combine(p,1,shift(a,x))
        combine(c,1,{(i,m*x):v for (i,m),v in r.items()})
    return p,c

def coeff_span(T, polys, prefer):
    """Echelon reduction on copies of the standard monomials."""
    class Module(Tableau):
        def key(self,m):
            x=next(iter(split({m:1})))
            return (prefer.get(x,1),x,super().key(m//x))
    H=Module(weights)
    for j,p in enumerate(polys):
        for m in T.standard:
            f,_=normal(T,shift(p,m))
            H.insert(f,{(j,m):1})
    return H
