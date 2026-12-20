#!/usr/bin/env python3
"""Generate the three scalar reductions for the five-root case at degree 400.

Run with Python 3 and SymPy.  The first computations guess the triangular
equations by expanding the cube and the fourth power of a Laurent series.
All identities, including the elimination denominators and both Bezout
relations, are proved again inside Lean against the Jacobian rows.
"""
from pathlib import Path
import re
import sympy as s
from sympy import expand as e
a,b,c,d,g,h,i=s.symbols('a b c d g h i')



def cp(A,B,N=13):
 return [e(sum(A[j]*B[k-j] for j in range(max(k+1-len(B),0),min(k+1,len(A))))) for k in range(N)]


def pwr(T,n,N=13):
 if n==1:return T
 if n%2:return cp(pwr(T,n-1,N),T,N)
 t=pwr(T,n//2,N)
 return cp(t,t,N)


def gen(D=d):
 T=[1,a,b,c,D,0,0,g,h,i]
 for j in range(10,13):T.append(-pwr(T,3)[j]/3)
 A=pwr(T,3)[:10]; B=pwr(T,4)
 Z=[s.factor(sum((3*(12-k+j)-4*(9-j))*A[j]*B[k-j] for j in range(max(k-12,0),min(k,9)+1))) for k in range(13,21)]
 return A,B,Z

A,B,Z=gen(1)
# Successive solutions of rows 13, 14 and 15. In row 15 set c = g*y.
im=s.solve(Z[0],i)[0]
Zi=[s.factor(t.subs(i,im)) for t in Z[1:]]
bm=s.solve(Zi[0],b)[0]
Zb=[s.factor(t.subs(b,bm)) for t in Zi[1:]]

# Transform rows 16 to 19 by x = a*g, y = 3*(x+h), z = g^4.
aa,bb,H=s.symbols('x y z')
T=[s.factor(e(t.subs({a:aa/g,c:g*bb,h:bb/3-aa})*g**j).subs(g**4,H)) for j,t in enumerate(Zb[1:-1])]

f=s.factor(-T[0]*s.Rational(3,16))
r=s.factor((-T[1]*s.Rational(3,2)-s.Rational(27,2)*aa*f)*2/17)
delt=s.factor(s.diff(f,aa)*s.diff(r,H)-s.diff(f,H)*s.diff(r,aa))
x,y,z=aa,bb,H
x0=s.factor(-(3-2*y**2)*s.diff(r,H))
z0=s.factor((3-2*y**2)*s.diff(r,aa))




def lp(v):
    return str(v).replace('**','^')
variables = 'a b c g h i'


def models():
    t = ['omit [IsAlgClosed K]\n']
    args = variables
    for n,ls in [('small',A),('large',B)]:
        t.append(f'def {n} ({args} : K) : ℕ → K')
        for k,p in enumerate(reversed(ls)):
            t.append(f'  | {k} => {lp(p)}')
        t.append('  | _ => 0\n')
    t.extend([
      'theorem Leading.models (l : Leading A B 1 1 J) :',
      f'    ∃ {args}, (∀ j, A.coeff j = small {args} j) ∧ (∀ j, B.coeff j = large {args} j) := by',
      '  obtain ⟨T,W,hd,ht,hw,h8,h7,h6,he⟩ := l.quotient',
      '  have ha : A.natDegree = 9 := l.pair.da',
      '  have hb : B.natDegree = 12 := l.pair.db',
      '  generalize ha₁ : T.coeff 2 = a',
      '  generalize hb₁ : T.coeff 1 = b',
      '  generalize hc₁ : T.coeff 0 = c'])
    for L,hd,n,k in [('A','ha',10,20),('B','hb',13,20),('T','hd',4,11),('W','hw',9,11)]:
        for j in range(n,k+1):
            t.append(f'  have {L.lower()}{j} : {L}.coeff {j} = 0 := coeff_eq_zero_of_natDegree_lt (by omega)')
    t += ['  have a9 := l.a9','  have b12 := l.b12']
    for k in range(1,13):
        n=21-k
        if 7<=k<=9:
            x=[g,h,i][k-7]
            t += [f'  obtain ⟨{x},a{9-k}⟩ : ∃ {x} : K, A.coeff {9-k} = {lp(A[k])} :=',
                  f'    ⟨(A.coeff {9-k}-({lp(A[k].subs(x,0))}))/3,by ring⟩']
        known=([f'a{j}' for j in range(max(0,9-k+(k<=6)),n+1)]
               +[f'b{j}' for j in range(13-k,n+1)])
        if k<=6:
            rn=12-k
            knownr=[f'a{j}' for j in range(10-k,rn+1)]+['ha₁','hb₁','hc₁','ht']+[f't{j}' for j in range(4,rn+1)]+[f'w{rn}' if k<4 else f'h{rn}']+([f'a{rn+1}'] if k>=5 else [])
            t += ['  have ⟨a%d,b%d⟩ : A.coeff %d = %s ∧'%(9-k,12-k,9-k,lp(A[k])),
                  '      B.coeff %d = %s := by'%(12-k,lp(B[k])),
                  f'    have hJ := l.row {n}',
                  f'    have hT := convolution he {rn}',
                  f'    norm_num [bracket,Finset.sum_range_succ,{",".join(known)}] at hJ',
                  f'    norm_num [Finset.sum_range_succ,{",".join(knownr)}] at hT',
                  '    constructor',
                  f'    · linear_combination hJ / {k} + 3*hT',
                  f'    · linear_combination hJ / {k} + 4*hT']
        else:
            t += [f'  have b{12-k} : B.coeff {12-k} = {lp(B[k])} := by',
                  f'    have hJ := l.row {n}',
                  f'    norm_num [bracket,Finset.sum_range_succ,{",".join(known)}] at hJ',
                  f'    linear_combination -hJ / {3*k}']
    t.append('  refine ⟨a,b,c,g,h,i,?_,?_⟩')
    for name,flag,m in [('small','a',9),('large','b',12)]:
        t += ['  · intro j',f'    by_cases hj : j ≤ {m}',
              '    · interval_cases j']
        t += [f'      · exact {flag}{j}' for j in range(m+1)]
        t += [f'    rw [coeff_eq_zero_of_natDegree_lt (by omega)]', f'    unfold {name}', '    split <;> first | omega | rfl']
    return '\n'.join(t)+'\n'



def reduced():
    t=['omit [IsAlgClosed K]\n','structure Reduced (a c g h : K) : Prop where',
       '  third : c = 3*a*g^2+3*g*h']
    for j,w in enumerate(Zb[1:-1]):
        t.append(f'  eq{16+j} : {lp(w)} = 0')
    lead = f'''theorem reduce_rows {{a b c g h i : K}} (l : Leading A B 1 1 J)
    (ha : ∀ j, A.coeff j = small a b c g h i j)
    (hb : ∀ j, B.coeff j = large a b c g h i j) :
    i = {lp(im)} ∧ b = {lp(bm)} ∧ Reduced a c g h := by'''
    t += ['',lead]
    def proof(k,comb):
        return [f'    have hr := l.row {21-k}',
                '    norm_num [bracket,Finset.sum_range_succ,ha,hb,small,large] at hr',
                f'    linear_combination {comb}']
    t += [f'  have hi : i = {lp(im)} := by',*proof(13,'hr / 156'),
          '  refine ⟨hi,?_⟩','  subst i',
          f'  have hB : b = {lp(bm)} := by',*proof(14,'-hr / 56'),
          '  refine ⟨hB,?_⟩','  subst b','  constructor']
    for k in range(15,20):
        lines=proof(k,'-hr / 60' if k==15 else 'hr')
        lines[0]='  · '+lines[0].strip()
        t+=lines
    return '\n'.join(t)+'\n'




def elim():
    D = s.Symbol("d")
    def hom(t):
        return e(s.cancel(t.subs({x:x/D,z:z/D})*D**3))
    s1=2*y**2-3
    t3,t4=[hom(v) for v in T[2:]]
    p1,p2=[s.cancel(t.subs({x:x0,z:z0,D:delt})/(s1*delt**n)) for t,n in [(t3,2),(t4,1)]]
    u,v,gcd=s.gcdex(delt,z0,y)
    u1,v1,gcd1=s.gcdex(p1,p2,y)
    assert gcd==1 and gcd1==1
    return f'''omit [IsAlgClosed K]



def lin (x y z : K) := {lp(f)}


def bis (x y z : K) := {lp(r)}


def delta (y : K) := {lp(delt)}


def numX (y : K) := {lp(x0)}


def numZ (y : K) := {lp(z0)}


def cubic (d x y z : K) := {lp(t3)}


def lastEq (d x y z : K) := {lp(t4)}


def firstFactor (y : K) := {lp(p1)}


def secondFactor (y : K) := {lp(p2)}

theorem det_ne (y z : K) (hz : delta y*z = numZ y) : delta y ≠ 0 := by
  intro hd
  rw [hd,zero_mul] at hz
  have he : ({lp(u)})*delta y + ({lp(v)})*numZ y = 1 := by
    unfold delta numZ
    ring
  rw [hd,← hz,mul_zero,mul_zero,add_zero] at he
  exact zero_ne_one he

theorem coprime_factors (y : K) :
    ({lp(u1)})*firstFactor y + ({lp(v1)})*secondFactor y = 1 := by
  unfold firstFactor secondFactor
  ring

theorem back_cubic (y : K) :
    cubic (delta y) (numX y) y (numZ y) = delta y^2*((2*y^2-3)*firstFactor y) := by
  unfold cubic delta numX numZ firstFactor
  ring

theorem back_last (y : K) :
    lastEq (delta y) (numX y) y (numZ y) = delta y*((2*y^2-3)*secondFactor y) := by
  unfold lastEq delta numX numZ secondFactor
  ring

theorem eliminate (x y z : K) (h₁ : lin x y z = 0) (h₂ : bis x y z = 0)
    (h₃ : cubic 1 x y z = 0) (h₄ : lastEq 1 x y z = 0) : z = 0 := by
  unfold lin at h₁
  unfold bis at h₂
  have hx : delta y*x = numX y := by
    unfold delta numX
    linear_combination ({lp(s.diff(r,z))})*h₁ - ({lp(s.diff(f,z))})*h₂
  have hz : delta y*z = numZ y := by
    unfold delta numZ
    linear_combination ({lp(s.diff(f,x))})*h₂ - ({lp(s.diff(r,x))})*h₁
  have hd := det_ne y z hz
  have hu : cubic (delta y) (delta y*x) y (delta y*z) = 0 := by
    unfold cubic at *
    linear_combination delta y^3*h₃
  have hv : lastEq (delta y) (delta y*x) y (delta y*z) = 0 := by
    unfold lastEq at *
    linear_combination delta y^3*h₄
  rw [hx,hz,back_cubic] at hu
  rw [hx,hz,back_last] at hv
  have hf := (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hd)
  have hg := (mul_eq_zero.mp hv).resolve_left hd
  have he : 2*y^2-3 = 0 := by
    by_contra hn
    have hc := coprime_factors y
    rw [(mul_eq_zero.mp hf).resolve_left hn,(mul_eq_zero.mp hg).resolve_left hn,
      mul_zero,mul_zero,add_zero] at hc
    exact zero_ne_one hc
  unfold numZ at hz
  rw [he,neg_zero,zero_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd
'''

def wrap(line):
    """Break long expressions only at additive signs or simp arguments."""
    pad = ' ' * (len(line)-len(line.lstrip())+4)
    result = []
    while len(line)>112:
        cuts = [m.end() for m in re.finditer(r'(?: [-+] |,)',line[:104])]
        if not cuts or cuts[-1]<24:
            break
        result.append(line[:cuts[-1]].rstrip())
        line = pad+line[cuts[-1]:].lstrip()
    return '\n'.join(result+[line])

def write(name, parent, title, body):
    header=f'''module

public import J2.Five400.{parent}

/-! # {title} -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial

variable {{K : Type*}} [Field K] [CharZero K] {{A B : K[X]}} {{J : K}}

/- Generated by tools/certificates/generate400_five.py. -/
set_option maxHeartbeats 2800000
'''
    text=body.replace('omit [IsAlgClosed K]\n\n','')
    text='\n'.join(wrap(line) for line in text.splitlines())
    dest=Path(__file__).resolve().parents[2]/'J2'/'Five400'/f'{name}.lean'
    dest.write_text(header+'\n'+text.strip()+'\n\nend J2.Five400\n',encoding='utf-8')


if __name__=='__main__':
    write('Model','Rows','A parametrization of the leading coefficients in degrees nine and twelve',models())
    write('Reduce','Model','The seven remaining nonconstant equations of the leading pair',reduced())
    write('Eliminate','Reduce','Elimination of the fourth power by two coprime polynomials',elim())
