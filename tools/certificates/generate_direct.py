"""Certificates for the direct triple. Uses python-flint for rational systems."""
from pathlib import Path
from math import prod
from sys import argv, set_int_max_str_digits

from direct import Direct, slot
from generate147 import Files
from linear import literal, lean_list, specialize

OUT = Path(__file__).resolve().parents[2]/'J2'/'Direct'
NAMES = {3:'Three',4:'Four',5:'Five'}


class Replay(Files):
    def __init__(self, k):
        self.elim = Direct(k).construct()
        self.ns = 'J2.Direct.'+NAMES[k]
        self.dest = OUT/NAMES[k]
        self.dest.mkdir(exist_ok=True)
        self.module = 'J2.Direct.Slots\npublic import J2.Check.Target'
        self.k = 0
        self.setup = f'\ndef equations := test {k}\n\ndef db0 : Book := []\n'

    def emit(self,name,description,body):
        source = f"""module

public import {self.module}

/-! # {description}

Rebuild with tools/certificates/generate_direct.py. Each original row
and cleared combination is checked by the kernel.
-/

@[expose] public section
namespace {self.ns}
open Check
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
{self.setup}{body}
end {self.ns}
"""
        path = self.dest/(name+'.lean')
        if not path.exists() or path.read_text()!=source:
            path.write_text(source)
        self.setup = ''
        self.module = f'{self.ns}.{name}'

    def vanish(self, degree, factors, power):
        x = self.elim
        m = prod(slot(0,j) for j in factors)
        ids,(delta,cert) = x.matrix().solve(degree,m**power,verbose=True)
        i = self.k
        self.k += 1
        n = self.k
        groups = [[cert[j:j+8] for j in range(i,min(i+64,len(cert)),8)]
                  for i in range(0,len(cert),64)]
        text = ''.join(f'\ndef g{n}_{u} : List Combo := {lean_list(group)}\n'
                       for u,group in enumerate(groups))
        bs = ','.join(f'g{n}_{u}' for u in range(len(groups)))
        t = '('+' * '.join('label '+str(j) for j in factors)+')'
        text += f"""
theorem kill{n} : vanishes db{i} {x.law} {literal(ids)} ({t}^{power})
    ({delta}) [{bs}] = true := by
  decide +kernel

def db{n} := specialize {t} db{i}

theorem holds{n} (h : Solution σ equations) : Holds σ db{n} :=
  (holds{i} h).power kill{n}
"""
        x.db = specialize(x.db,m)
        x.law += 1
        x.conditions = [p for v,_,p in x.db if not v and p]
        x.free.pop(m,None)
        return text

    def build(self):
        x = self.elim
        k = x.c.k
        end = len(x.steps)
        self.emit('High','The quadratic relation and the successive high coefficients',
                  self.until(end-1))
        self.emit('Low','The residual equations and the source factors',self.until(end))
        if k==3:
            text = self.vanish(15,[3],15)
        elif k==4:
            text = self.vanish(22,[4],22)
            self.emit('First','Vanishing of the coefficient of weight one',text)
            text = self.vanish(16,[3],8) + self.vanish(16,[2,0],2)
        elif k==5:
            text = self.vanish(31,[5],31)
            self.emit('First','Vanishing of the coefficient of weight one',text)
            text = self.vanish(27,[3],9)
        else:
            raise ValueError(k)
        if k!=4:
            j = x.db.index((slot(3,0),1,{})) if (slot(3,0),1,{}) in x.db else next(
                j for j,(v,d,p) in enumerate(x.db) if v==slot(3,0) and not p)
            proof = f"""  intro σ h hn _
  exact hn ((holds{self.k} h).reduced (c := ({x.db[j][1]},[({j},1,1)])) (by decide +kernel))"""
        else:
            j = next(j for j,(v,d,p) in enumerate(x.db) if v==slot(1,1) and not p)
            proof = f"""  intro σ h _ hc
  have hh := holds{self.k} h
  have hb : value σ (label 33) = 0 :=
    hh.reduced (c := ({x.db[j][1]},[({j},1,1)])) (by decide +kernel)
  have hz : value σ (label 2 * label 0) = 0 :=
    hh.reduced (c := (1,[(0,1,1)])) (by decide +kernel)
  rw [value_mul,mul_comm] at hz
  exact hc (by rw [hb,hz,sub_zero])"""
        self.emit('End','The low rows force a source factor to vanish',text+f"""
theorem impossible : Impossible K {k} := by
{proof}
""")


if __name__ == '__main__':
    set_int_max_str_digits(0)
    for arg in argv[1:] or ('3','4'):
        Replay(int(arg)).build()
