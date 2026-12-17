"""Characteristic-zero certificates for the ramified ninefold branch in degree 252.

The variables of the three polynomials use exactly the slots from Grid.lean.
The elimination is over the rationals or a sextic quotient. Lean verifies all
products, substitutions and row combinations over the original field.
"""
from pathlib import Path
from flint import fmpq_poly as Poly
from linear import clear, form, expand, lean_list, literal, prime_labels, split_check, split_extension
from fifteen import Algebra, one

labels = prime_labels()


def slot(k,i,j):
    return labels[36*k+6*i+j]


def grid(k,i,j):
    if i < 0 or j < 0 or i+j > 3+k:
        return 0
    if k == 0 and (i,j) == (0,3):
        return 1
    if k <= 1 and i <= 1 and j == 0:
        return 0
    if k == 1 and ((i <= 1 and j >= 3) or i == 4):
        return 0
    return slot(k,i,j)


A,B,L,U,V = [slot(*t) for t in [(0,0,2),(0,0,1),(1,0,1),(1,0,2),(2,0,0)]]
X,Y,C,D,E = [slot(0,i,j) for i,j in [(1,1),(1,2),(2,0),(2,1),(3,0)]]
J,d,c,t = labels[108:112]
G = slot(1,2,0)
rule = [27,-216,774,-1588,1953,-1350,405]
linear = [-2169,15270,-45553,74772,-66960,25920]
source = [-7182,46752,-135038,215748,-189000,71280]
cases = ['Positive','Negative','Odd']


def start(case):
    def powers(cs):
        return {L**i:a for i,a in enumerate(cs)}

    if case == 'Odd':
        return [(0,1,powers(rule)),(A,1,{1:1}),(U,1,{1:1}),(V,1,{}),
                (B,405,powers(linear)),(J,405,powers(source))]
    pos = case == 'Positive'
    return [(0,1,{}),(A,1,{}),(B,1,{1:1}),(U,1,{1:1} if pos else {}),
            (L,1,{} if pos else {1:1}),(V,1,{}),(J,1,{1:12 if pos else -12})]


def row(i,j):
    # Two additional equations from the inverse shear.
    if j == 16:
        return [(C,C,1),(C,B*d,-2),(B*d,B*d,1),(G,1,1),(L,d,-1)]
    if j == 17:
        return [(C,L,3),(B,G,-3),(slot(2,0,1),1,1)]
    if j >= 40:
        return [(i*j,1,1),(i,j,-1)]

    out = []
    def bracket(r,s,h,n,a,b,z=1,w=1):
        for k in range(a+1):
            for u in range(b+1):
                x,y = grid(h,k,u),grid(n,a-k,b-u)
                v = w*((r-k)*(b-u)-u*(s-a+k))
                if x*y*v:
                    out.append((z*x,y,v))
    for k in range(i+1):
        for u in range(j+1):
            if z:=grid(0,k,u):
                bracket(3,5,0,2,i-k,j-u,z,2)
    bracket(4,5,1,2,i-2,j)
    for k in range(i+1):
        for u in range(j+1):
            if z:=grid(1,k,u):
                bracket(3,4,0,1,i-k,j-u,z,-3)
    # Only the source through weight six is needed.
    assert i <= 6
    src = {(0,3):[(J,1,-2)],(2,2):[(J,d,-4)],(3,2):[(J,c,-4)],
           (4,2):[(J,t,-4)],(4,1):[(J*d,d,-2)],(5,1):[(J*c,d,-4)],
           (6,1):[(J*t,d,-4),(J*c,c,-2)]}
    return out + src.get((i,j),[])


def targets(i):
    first = [[],[slot(1,1,1),slot(1,1,2),Y],[G,slot(1,2,1),slot(1,2,2),C,D,d],
             [slot(1,3,0),slot(1,3,1),E,c],[t],[],[]]
    return first[i]+[slot(2,i,j) for j in range(6-i) if i+j and i < 5]


def weight(x):
    if x in (d,c,t):
        return [d,c,t].index(x)+2
    return labels.index(x)%36//6


class Nine(Algebra):
    def __init__(self,case):
        self.case = case
        self.y = L if case == 'Odd' else 2
        self.rule = Poly(rule if case == 'Odd' else [0,1])
        self.db = start(case)
        # Each layer solves the coefficients of T and the named unknowns
        # in targets(). Any variables left free have strictly positive weight.
        self.free = [X]
        self.stages = []

    def stage(self,db,specs,xs):
        ls,ps = [],[]
        for i,j in specs:
            m,p = expand(db,row(i,j))
            if self.group(p):
                ls.append((i,j,m))
                ps.append(p)
        out = self.echelon(ps,xs) if xs else [
            (0,self.group(p),{j:one}) for j,p in enumerate(ps)
        ]
        fresh,cs = [],[]
        for x,p,c in out:
            den,r = clear(self.ungroup(p))
            fresh.append((x,den,r))
            k,u = clear({m:a*den for m,a in self.certificate(c).items()})
            cs.append((k,[(j,m,v) for (j,m),v in sorted(u.items())]))
        return (ls,fresh,cs),ps

    def products(self,aux):
        # The cubic terms are read as pairs (xy,z). First expand just the
        # products xy using the formulas known before this weight.
        ls,fs,cs = [],[],[]
        for i,(x,y) in enumerate(aux):
            m,p = expand(self.db,[(x,y,1)])
            den,r = clear(self.ungroup({k:v/m for k,v in self.group(p).items()}))
            ls.append((x,y,m))
            fs.append((x*y,den,r))
            cs.append((m,[(i,1,-den)]))
        return ls,fs,cs

    def layer(self,i):
        specs = [(i,j) for j in range(1,11-i)]
        if i == 2:
            specs += [(0,17)]
        if i == 4:
            specs += [(0,16)]
        known = {x for x,d,p in self.db if x}
        used = {m for j,k in specs for x,y,_ in row(j,k) for m in (x,y)}
        aux = []
        for m in sorted(used):
            for x in sorted(known):
                if m > x and m%x == 0:
                    aux.append((x,m//x))
                    break
        temp = self.products(aux)
        # Leave D and E free whenever possible. This keeps the rational
        # representatives small. Product formulas are local to one layer.
        xs = sorted(targets(i),key=lambda x: x in (D,E))
        part,expanded = self.stage(temp[1]+self.db,specs,xs)
        self.stages.append((temp,part,expanded))
        fresh = part[1]
        solved = {x for x,d,p in fresh if x}
        self.free.extend(x for x in xs if x not in solved)
        self.db = fresh+self.db
        print(i,'solved',len(solved),'free',self.free,'residual',len(fresh)-len(solved),
              'aux',len(aux),'size',len(literal(temp)),len(literal(part)),flush=True)

    def generate(self):
        for i in range(7):
            self.layer(i)

    def finish(self,limit=6):
        # Multiply the remaining equations by monomials of matching parity
        # up to weight six and find a nonzero constant in their span.
        weights = {x:weight(x) for x in self.free}
        def monomials(k,ws):
            if k >= 0 and k%2 == 0:
                yield 1
            for i,x in enumerate(ws):
                if k >= weights[x]:
                    for m in monomials(k-weights[x],ws[i:]):
                        yield m*x
        mids = sorted(set(monomials(limit,self.free)),reverse=True)
        originals = []
        polys = []
        for idx,(x,den,p) in enumerate(self.db[:-len(start(self.case))]):
            if x or not p:
                continue
            m = self.group(p)
            if not m:
                continue
            def w(k):
                u = 0
                for v in self.free:
                    while k%v==0:
                        u+=weights[v]
                        k//=v
                assert k==1, k
                return u
            deg = max(map(w,m))
            for u in monomials(limit-deg,self.free):
                z = {r*u:v for r,v in p.items()}
                assert set(self.group(z)).issubset(mids)
                originals.append((idx,u))
                polys.append(z)
        print('matrix',len(polys),len(mids))
        for x,r,combo in self.echelon(polys,mids):
            if x==1:
                assert not r
                k,v = clear(self.certificate(combo))
                ids = sorted({originals[i][0] for i,t in v})
                cert = [(ids.index(originals[i][0]),originals[i][1]*t,int(a)) for (i,t),a in v.items()]
                print('finish',len(str(k)),len(ids),len(cert),len(literal(cert)))
                return ids,k,cert
        raise ValueError(self.case)

    def write(self,root):
        ids,k,cert = self.finish()
        name = self.case
        previous = 'Base'
        base = name.lower()+'Base'
        path = root
        if name=='Odd':
            path = root/name
            path.mkdir(exist_ok=True)
        ns = 'J2.TwoFiftyTwo.DoubleCover'
        count = len(start(name))
        text = ''
        def save(file,title):
            filename=path/(file+'.lean')
            split = name == 'Odd' and file != 'Initial'
            extra = '\nimport J2.Check.RelationBlocks' if split else ''
            sync = '\nset_option Elab.async false' if split else ''
            filename.write_text(f"""module

public import {ns}.{previous}{extra}

/-! # {title}

Generated by tools/certificates/generate252_nine.py. The kernel checks
every identity against the original coefficient system.
-/

@[expose] public section
namespace {ns}.{name}
open Check
set_option maxRecDepth 32768
set_option maxHeartbeats 0{sync}

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
{text}
end {ns}.{name}
""")

        for i,(aux,part,expanded) in enumerate(self.stages):
            ps,fs,cs = aux
            ls,gs,ds = part
            db = f'db{i-1}' if i else base
            prev = f'solved{i-1} h h₀' if i else 'h₀'
            products = proof = '  decide +kernel'
            witness = ''
            if name == 'Odd' and i >= 3:
                products = '  unfold extension\n' + split_check('batch_split',len(fs),12)
                if i <= 4:
                    # Each dense combination reuses most of the expanded rows.
                    witness,proof = split_extension(f'expanded{i}',expanded,len(gs),2,2)
                else:
                    # The last two stages use a single input row per certificate.
                    proof = '  unfold extension\n' + split_check('batch_split',len(gs),2)
            text+=f"""
def splits{i} : Lines := {lean_list(ps)}
def products{i} : Book := {lean_list(fs)}
def expansion{i} : List Cert := {lean_list(cs)}

theorem expand{i} :
    extension system {db} {count-len(start(name))} splits{i} products{i} expansion{i} = true := by
{products}

def rows{i} : Lines := {lean_list(ls)}
def part{i} : Book := {lean_list(gs)}
def proofs{i} : List Cert := {lean_list(ds)}
{witness}
theorem check{i} :
    extension system (products{i} ++ {db}) {count+len(fs)-len(start(name))} rows{i} part{i} proofs{i} = true := by
{proof}

def db{i} := part{i} ++ {db}

theorem solved{i} (h : Data σ) (h₀ : Holds σ {base}) : Holds σ db{i} := by
  have hd := {prev}
  have hs := h.sol.extend (h.sol.extend hd expand{i}) check{i}
  intro f hf
  rcases List.mem_append.mp hf with h₁|h₁
  · exact hs f (List.mem_append_left _ h₁)
  exact hd f h₁
"""
            count+=len(gs)
            if name=='Odd' and i in (2,4,5):
                file={2:'Initial',4:'Fourth',5:'Fifth'}[i]
                save(file,f'Equations through weight {i} in the sextic case')
                previous = name+'.'+file
                text=''
        text+=f"""
def witness : Cert := ({k},{lean_list(cert)})

theorem exclude (h : Data σ) (h₀ : Holds σ {base}) : False :=
  (solved6 h h₀).end_linear (n := {count-len(start(name))}) (ids := {literal(ids)}) (c := witness)
    (by decide +kernel)
"""
        save('Close' if name=='Odd' else name,{'Odd':'The sextic case at weight six',
            'Negative':'The rational case with source coefficient minus twelve',
            'Positive':'The rational case with source coefficient twelve'}[name])

if __name__ == '__main__':
    dest = Path(__file__).resolve().parents[2]/'J2'/'TwoFiftyTwo'/'DoubleCover'
    for case in cases:
        s = Nine(case)
        s.generate()
        s.write(dest)
