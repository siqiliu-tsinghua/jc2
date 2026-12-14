"""Exact witnesses for the quadratic spectrum in §3.20."""
from pathlib import Path
from math import prod
from fractions import Fraction as F
from flint import fmpq_poly as Poly
from fifteen import Algebra, one
from linear import clear, form, expand, lean_list, literal, prime_labels, stage

labels = prime_labels()


def slot(k,i,j):
    return labels[78*k+13*i+j] if i >= 0 and j >= 0 and 2*i+j <= 5+7*k and i <= j+1+2*k else 0


J,a,e,f,I = labels[156:161]
b,L = slot(0,2,1), slot(0,0,4)
free = slot(1,0,10)
units = [(x,1,{1:1}) for x in [slot(0,0,5),slot(0,1,3),slot(1,0,12)]]
source = {(7,3):(J,1,1), (6,2):(I,1,2), (5,2):(J,f,1),
          (5,1):(I,e,1), (4,2):(J,a,2)}


def system(i,j):
    if i==8:
        if j==0:
            return [(slot(0,1,0),1,1),(b,e,-1)]
        return [(I,1,1),(J,e,-1)]
    assert 2*i+j >= 10
    line = []
    for k in range(i+1):
        for l in range(j+1):
            u,v,w = slot(0,k,l),slot(1,i-k,j-l),l*i-k*j
            if u*v*w:
                line.append((u,v,w))
    if (i,j) in source:
        line.append(source[i,j])
    return line


def specs(h):
    return [(i,17-h-2*i) for i in range(1,(16-h)//2+1)]


def variables(h):
    return [x for k in [0,1] for i in range(6)
            if (x:=slot(k,i,5+7*k-h-2*i)) and x not in (L,free,slot(0,0,0))]


def top():
    db = units.copy()
    pieces = []
    for (i,j),x in zip(specs(0), [slot(1,k,12-2*k) for k in range(1,6)]+[0,J]):
        line = system(i,j)
        _,p = expand(db,line)
        if x:
            fac = p.pop(x)
            d,v = clear({m:F(-t,fac) for m,t in p.items()})
        else:
            d,v = 1, {1:-26,b:300,b*b:-1125,b**3:1250}
        fresh = [(x,d,v)]
        ls,cs = stage({(i,j):line},db,fresh)
        pieces.append((ls,fresh,cs))
        db = fresh+db
    return db,pieces


class Spectrum(Algebra):
    def __init__(self):
        self.y = b
        self.db, self.pieces = top()
        self.law = self.db[1]
        self.rule = self.group(form(self.law),False)[1]

    def lines(self,coords):
        indices,ps = [],[]
        for i,j in coords:
            den,poly = expand(self.db,system(i,j))
            if poly:
                indices.append((i,j,den))
                ps.append(poly)
        return indices,ps

    def save(self,ls,out):
        fresh,cs = [],[]
        for x,p,c in out:
            den,r = clear(self.ungroup(p))
            fresh.append((x,den,r))
            k,u = clear({m:a*den for m,a in self.certificate(c).items()})
            cs.append((k,[(j,m,v) for (j,m),v in sorted(u.items())]))
        self.pieces.append((ls,fresh,cs))
        self.db = fresh+self.db
        return fresh

    def solve(self,h):
        coords = specs(h) + ([(8,0),(8,1)] if h==3 else [])
        xs = variables(h) + ([I] if h==3 else []) + ([f] if h==5 else [])
        ls,ps = self.lines(coords)
        out = self.echelon(ps,xs)
        return self.save(ls,out)

    def tests(self):
        # At layer seven the unknown last quadratic G enters as 5(FG'-F'G),
        # F=1+Z+bZ^2. Write R=r0+...+r3 Z^3 for the known part.
        # The sum of the two residues of R/F^2 is proportional to r3.
        # After removing that term, each residue is, up to a nonzero factor,
        # r1-2*b*r0-2*r2. These combinations kill G identically.
        ls,ps = self.lines(specs(7))
        assert len(ls) == 4
        out = []
        for coeff in [[0,0,0,1],[-2*Poly([0,1]),1,-2,0]]:
            x,combo = {},{}
            for j,(v,(_,_,d)) in enumerate(zip(coeff,ls)):
                if v:
                    combo[j] = one*v/d
                    self.update(x,combo[j],self.group(ps[j]))
            assert set(x) <= {a,L**7,L**4*e,L*e**2}
            out.append((0,x,combo))
        return self.save(ls,out)

    def target(self,power):
        # Eliminate a^power in the homogeneous variables of weights 1,3,7.
        self.constraints = [i for i,(x,_,_) in enumerate(self.db) if not x][:3]
        polys,ids = [],[]
        for r,w in [(0,7),(1,7),(2,6)]:
            for k in range(power+1):
                for j in range((7*power-w-7*k)//3+1):
                    t = a**k*e**j*L**(7*power-w-7*k-3*j)
                    ids.append((r,t))
                    polys.append({m*t:v for m,v in form(self.db[self.constraints[r]]).items()})
        out = self.echelon(polys,[])
        p,combo = {a**power:one},{}
        for _,v,c in out:
            m = min(v)
            assert v[m] == one
            if m in p:
                s = -p[m]
                self.update(p,s,v)
                self.update(combo,s,c)
        assert not p, p
        scale,lin = clear({(ids[j][0],ids[j][1]*k):v for (j,k),v in self.certificate(combo).items()})
        return scale, [(j,k,v) for (j,k),v in sorted(lin.items())]


def main():
    S = Spectrum()
    for h in range(1,7):
        S.solve(h)
    S.tests()
    scale,lin = S.target(2)
    parts = ["""module

public import J2.TwoFiftyTwo.Spectrum.Normalize
public import J2.Check.Target

/-! # The cubic angle, homogeneous layers and the two seventh-order residues

Generated by tools/certificates/generate252_spectrum.py. The seventh layer
uses the two coordinates of the obstruction modulo the quadratic spectrum.
-/

@[expose] public section
namespace J2.TwoFiftyTwo.Spectrum.Laws
open Check

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}
"""]
    db = units
    for i,(ls,fs,cs) in enumerate(S.pieces,1):
        old = 'units' if i==1 else f'db{i-1}'
        prev = 'u' if i==1 else f'(proof{i-1} h u)'
        if i<=7:
            check = f'stage system {old}'
            method = 'step'
        else:
            check = f'extension system {old} {db.index(S.law)}'
            method = 'extend'
        if i==6:
            parts.append('/-- The cubic equation for the quadratic coefficient of F. -/')
        if 8<=i<=13:
            parts.append(f'/-- Relative weight {i-7}. -/')
        if i==14:
            parts.append('/-- The two residues in the basis r₃ and r₁ − 2 b r₀ − 2 r₂. -/')
        parts.append(f"""def data{i} : Book := {lean_list(fs)}
def db{i} := data{i} ++ {old}

theorem check{i} : {check}
    {literal(ls)} data{i}
    {lean_list(cs)} = true := by decide +kernel

theorem proof{i} (h : Solution σ system) (u : Holds σ units) : Holds σ db{i} :=
  h.{method} {prev} check{i}
""")
        db = fs+db
    assert db==S.db
    chunks = [lin[i:i+5] for i in range(0,len(lin),5)]
    parts.append(f"""theorem final_check : vanishes db14 {db.index(S.law)} {literal(S.constraints)} (origin^2)
    {scale}
    {lean_list([chunks])} = true := by decide +kernel

theorem zero (h : Solution σ system) (u : Holds σ units) : value σ origin = 0 := by
  have he := (proof14 h u).target final_check
  rw [value_pow] at he
  exact eq_zero_of_pow_eq_zero he

end J2.TwoFiftyTwo.Spectrum.Laws
""")
    Path("J2/TwoFiftyTwo/Spectrum/Laws.lean").write_text("\n".join(parts))


if __name__ == "__main__":
    main()
