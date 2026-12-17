"""Generate the two families of kernel-replayed coefficient certificates."""
from pathlib import Path
from chart147 import Elimination
from linear import lean_list, literal, split_check
from extension147 import Macaulay

OUT = Path(__file__).resolve().parents[2]/'J2'/'OneFortySeven'
ROOT = 'J2.OneFortySeven'


class Files:
    def __init__(self, elimination):
        self.elim = elimination
        self.r = r = elimination.c.r
        self.v = v = elimination.c.v
        self.ns = ('Square' if r == 2 else 'Cube')+('' if v else 'Zero')
        self.dest = OUT/self.ns
        self.dest.mkdir(exist_ok=True)
        self.module = f'{ROOT}.System\npublic import J2.Check.Relation'
        self.k = 0
        self.setup = f'\ndef equations := system {r} {v}\n\ndef db0 : Book := []\n'

    def emit(self,name,description,body):
        source = f"""module

public import {self.module}

/-! # {description}

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace {ROOT}.{self.ns}
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
{self.setup}{body}
end {ROOT}.{self.ns}
"""
        path = self.dest/(name+'.lean')
        if not path.exists() or path.read_text()!=source:
            path.write_text(source)
        self.setup = ''
        self.module = f'{ROOT}.{self.ns}.{name}'

    def layer(self, *, width=None):
        law,rows,fresh,certs = self.elim.steps[self.k]
        n = self.k
        self.k += 1
        k = self.k
        verify = f'Check.stage equations db{n}' if law is None else f'extension equations db{n} {law}'
        check = '  decide +kernel'
        if width is not None:
            assert law is not None
            check = '  unfold extension\n' + split_check('batch_split',len(fresh),width)
        step = 'step' if law is None else 'extend'
        proof = 'start σ' if n==0 else f'holds{n} h'
        return f"""
def rows{k} : Lines := {lean_list(rows)}

def facts{k} : Book := {lean_list(fresh)}

def certs{k} : List Cert := {lean_list(certs)}

theorem ok{k} : {verify} rows{k} facts{k} certs{k} = true := by
{check}

def db{k} : Book := facts{k} ++ db{n}

theorem holds{k} (h : Solution σ equations) : Holds σ db{k} :=
  h.{step} ({proof}) ok{k}
"""

    def until(self,limit):
        return ''.join(self.layer() for _ in range(self.k,limit))

    def build(self):
        end = len(self.elim.steps)
        r = self.r
        if not self.v:
            self.emit('End','The subleading angular coefficient cannot vanish',
                      self.until(end)+f"""
theorem impossible : Impossible K {r} 0 := by
  intro σ h hn
  exact hn ((holds{end} h).reduced (c := (1,[(0,1,1)])) (by decide +kernel))
""")
            return
        ids, (delta, cert) = Macaulay(self.elim).solve(20 if r==2 else 24)
        ids = self.elim.restrict(ids)
        base = 9 if r==2 else 11
        self.emit('Base', 'Normalization of the border and angular polynomials',self.until(base))
        levels = [5,10,13,15,17] if r==2 else [4,7,9,10,11,12,13,14,15]
        for i in levels:
            if base+i > end:
                i = end-base
            self.emit(f'To{i}',f'Weighted equations through order {i}',self.until(base+i))
            if self.k == end:
                break
        groups = [[cert[j:j+8] for j in range(i,min(i+64,len(cert)),8)]
                  for i in range(0,len(cert),64)]
        self.module += '\npublic import J2.Check.Grouped'
        text = ''.join(f'\ndef group{i} : List Combo := {lean_list(group)}\n'
                       for i,group in enumerate(groups))
        text += f"""
def blocks : Groups := [{','.join('group'+str(i) for i in range(len(groups)))}]

def constantTerm : ℤ := {delta}

theorem unit : nonzeroConst db{end} {self.elim.law} {literal(ids)} constantTerm blocks = true := by
  decide +kernel

theorem impossible : Impossible K {r} 1 := by
  intro σ h _
  exact (holds{end} h).end_grouped unit
"""
        self.emit('End','An integer combination giving a nonzero constant',text)


if __name__ == '__main__':
    for r,n in [(2,17),(3,15)]:
        for v in (0,1):
            x=Elimination(r,v).construct(n)
            Files(x).build()
