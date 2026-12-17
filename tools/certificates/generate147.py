"""Generate the two families of kernel-replayed coefficient certificates."""
from pathlib import Path
from chart147 import Elimination
from linear import expand, form, grouped_cuts, lean_list, literal, split_check, split_extension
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

    def emit(self,name,description,body,helper=''):
        sync = '\nset_option Elab.async false' if helper else ''
        source = f"""module

public import {self.module}{helper}

/-! # {description}

Rebuild with tools/certificates/generate147.py. Every displayed row and
integer combination is checked against the polynomial identities in Lean.
-/

@[expose] public section
namespace {ROOT}.{self.ns}
open Check

set_option maxRecDepth 16384
set_option maxHeartbeats 0{sync}

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
{self.setup}{body}
end {ROOT}.{self.ns}
"""
        path = self.dest/(name+'.lean')
        if not path.exists() or path.read_text()!=source:
            path.write_text(source)
        self.setup = ''
        self.module = f'{ROOT}.{self.ns}.{name}'

    def layer(self, *, width=None, row_width=None):
        law,rows,fresh,certs = self.elim.steps[self.k]
        n = self.k
        self.k += 1
        k = self.k
        verify = f'Check.stage equations db{n}' if law is None else f'extension equations db{n} {law}'
        check = '  decide +kernel'
        witness = ''
        if row_width is not None:
            # Reconstruct db{n} in the same order as the emitted facts ++ db.
            assert law is not None and width is not None
            db = [f for _,_,fs,_ in reversed(self.elim.steps[:n]) for f in fs]
            expanded = [expand(db,self.elim.c.rows[i,j]) for i,j,_ in rows]
            assert [d for d,_ in expanded] == [d for _,_,d in rows]
            witness,check = split_extension(f'expanded{k}',[p for _,p in expanded],
                                            len(fresh),row_width,width)
        elif width is not None:
            assert law is not None
            check = '  unfold extension\n' + split_check('batch_split',len(fresh),width)
        step = 'step' if law is None else 'extend'
        proof = 'start σ' if n==0 else f'holds{n} h'
        return f"""
def rows{k} : Lines := {lean_list(rows)}

def facts{k} : Book := {lean_list(fresh)}

def certs{k} : List Cert := {lean_list(certs)}
{witness}
theorem ok{k} : {verify} rows{k} facts{k} certs{k} = true := by
{check}

def db{k} : Book := facts{k} ++ db{n}

theorem holds{k} (h : Solution σ equations) : Holds σ db{k} :=
  h.{step} ({proof}) ok{k}
"""

    def until(self,limit,**options):
        return ''.join(self.layer(**options) for _ in range(self.k,limit))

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
            # Dense rows occur in nearly every certificate of the last layers.
            split = r == 3 and i >= 12
            options = dict(row_width=2,width=2) if split else {}
            helper = '\nimport J2.Check.RelationBlocks' if split else ''
            self.emit(f'To{i}',f'Weighted equations through order {i}',
                      self.until(base+i,**options),helper)
            if self.k == end:
                break
        groups = [[cert[j:j+8] for j in range(i,min(i+64,len(cert)),8)]
                  for i in range(0,len(cert),64)]
        sizes = [len(form(self.elim.db[i])) for i in ids]
        cuts = grouped_cuts(sizes,groups,11000)
        helper = inputs = ''
        check = '  decide +kernel'
        if cuts:
            helper = (f'\nmeta import {self.module}\nmeta import J2.Check.Grouped'
                      '\nimport J2.Check.GroupedCheck')
            inputs = f'\nprivate abbrev inputs : List Check.Sum := {literal(ids)}.map (reads db{end})\n'
            check = f'  unfold nonzeroConst\n  verify_grouped inputs blocks {literal(cuts)}'
        self.module += '\npublic import J2.Check.Grouped'
        text = ''.join(f'\ndef group{i} : List Combo := {lean_list(group)}\n'
                       for i,group in enumerate(groups))
        text += f"""
def blocks : Groups := [{','.join('group'+str(i) for i in range(len(groups)))}]

def constantTerm : ℤ := {delta}
{inputs}
theorem unit : nonzeroConst db{end} {self.elim.law} {literal(ids)} constantTerm blocks = true := by
{check}

theorem impossible : Impossible K {r} 1 := by
  intro σ h _
  exact (holds{end} h).end_grouped unit
"""
        self.emit('End','An integer combination giving a nonzero constant',text,helper)


if __name__ == '__main__':
    for r,n in [(2,17),(3,15)]:
        for v in (0,1):
            x=Elimination(r,v).construct(n)
            Files(x).build()
