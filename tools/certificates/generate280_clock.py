"""Produce exact clock eliminations and the finite comparison of two angles.

The normalized mother has residual factor 1 + (R-1-B)X + B X².
Its auxiliary has six coefficients.  All elimination identities are
checked in Lean, as is the characteristic-23 comparison.
"""
from pathlib import Path

import sympy as sy
from flint import nmod_mat, nmod_poly

from generate168 import groups
from generate280 import certificate, doc, write
from linear import clear, combine, lean_list, literal
from reduction import Q, scaled, sparse, sumof

r, b, x, y = sy.symbols("r b x y")
cs = sy.symbols("g0:6")
variables = [r,b,*cs]
A = x*(x-1)
M = 1+(r-1-b)*x+b*x**2
G = sum(u*x**j for j,u in enumerate(cs))
raw = sy.Poly(4*A*M*sy.diff(G,x)+(A*sy.diff(M,x)-11*sy.diff(A,x)*M)*G-4,x)
assert raw.degree() == 7
clock = [raw.nth(i) for i in range(8)]


def rep(p):
    return sparse(p, variables)


def zpoly(p):
    scale, f = clear(rep(p))
    assert scale == 1
    return f


def lin(proof):
    return {(i,m):k for i,h in enumerate(proof) for m,k in rep(h).items()}


def cancel(j):
    p = clock[j]
    coeff = [sy.S.Zero]*8
    coeff[j] = sy.S.One
    for i in reversed(range(6)):
        u = sy.expand(p).coeff(cs[i])/(11-4*i)
        p = sy.expand(p - u*clock[i])
        coeff[i] = -u
    q = sy.Poly(p,r,b).primitive()[1].as_expr()
    return q, [sy.expand(v*sy.cancel(q/p)) for v in coeff]


def dense(p, t):
    return list(map(int,sy.Poly(p,t).all_coeffs()[::-1]))


def eliminate():
    parts = doc("Check.Horner Check.Cascade", "Clock elimination for two fivefold points")
    rows = [zpoly(p) for p in clock]
    (f, cf), (g, cg) = cancel(6), cancel(7)
    tail = [zpoly(f),zpoly(g)]
    checks = [certificate(rows,q,lin(h)) for q,h in zip(tail,[cf,cg])]
    parts.append(f"""def clock : List Check.Sum := {lean_list(rows)}

private def tail : List Check.Sum := {lean_list(tail)}

private def triangle : List Cert := {lean_list(checks)}

private theorem tail_ok : Check.divide 1 clock tail triangle = true := by decide +kernel
""")
    # The characteristic-zero clock resultant and its specialization at R=1.
    resultant = sy.resultant(f,g,b)
    poly = sy.Poly(sy.cancel(resultant/(r-1)**3),r).primitive()[1].as_expr()
    if poly.coeff(r,18) < 0:
        poly = -poly
    goal = sy.expand(poly*(r-1)**3)
    s,t,c0 = sy.gcdex(f,g,b)
    cf, cg = [sy.cancel(p*goal/c0) for p in (s,t)]
    n, cert = certificate(tail,zpoly(goal),lin([cf,cg]))
    parts.append(f"""def residual : List ℤ := {dense(poly,r)}

private def eliminateProof : Groups := {lean_list(groups(cert))}

private theorem eliminate_ok : Check.identity tail
    (mul (Horner.encode 2 residual) (Horner.encode 2 [-1,3,-3,1]))
    {n} eliminateProof = true := by decide +kernel
""")
    cubic = 5*b**3+6*b**2+20*b+120
    s,t,c0 = sy.gcdex(f.subs(r,1),g.subs(r,1),b)
    cf,cg = [sy.cancel(p*cubic/c0) for p in (s,t)]
    h = sy.cancel((cubic-cf*f-cg*g)/(r-1))
    n, cert = certificate([zpoly(r-1)]+tail,zpoly(cubic),lin([h,cf,cg]))
    parts.append(f"""private def symmetricProof : Groups := {lean_list(groups(cert))}

private theorem symmetric_ok : Check.identity (Horner.encode 2 [-1,1] :: tail)
    (Horner.encode 3 [120,20,6,5]) {n} symmetricProof = true := by decide +kernel
""")
    # Project to Y=R^7 before the finite-field comparison. This keeps
    # both degrees of the bivariate Bezout identity below 32.
    q = sy.Poly(sy.resultant(poly,y-r**7,r),y).primitive()[1].as_expr()
    target = q.subs(y,r**7)
    quotient = sy.cancel(target/poly)
    n, cert = certificate([zpoly(poly)],zpoly(target),lin([quotient]))
    parts.append(f"""def seventh : List ℤ := {dense(q,y)}

private def seventhProof : Groups := {lean_list(groups(cert))}

private theorem seventh_ok : Check.identity [Horner.encode 2 residual]
    (Horner.encode 128 seventh) {n} seventhProof = true := by decide +kernel

theorem eliminate (h : Zeroes σ clock) :
    (value σ 2 = 1 ∨ Horner.val (value σ 2 ^ 7) seventh = 0) ∧
    (value σ 2 = 1 → 5*value σ 3^3+6*value σ 3^2+20*value σ 3+120 = 0) := by
  have ht := h.divide (by rw [value_one]; exact one_ne_zero) tail_ok
  constructor
  · have he := ht.identity eliminate_ok
    rw [eval_mul,Horner.encode_eval,Horner.encode_eval] at he
    rcases mul_eq_zero.mp he with hz|hz
    · right
      have hv := ((Check.empty σ).cons
        ((Horner.encode_eval σ 2 residual).trans hz)).identity seventh_ok
      rwa [Horner.encode_eval,show value σ 128 = value σ 2 ^ 7 from value_pow σ 2 7] at hv
    left
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 3)
    norm_num [Horner.val] at hz
    linear_combination hz
  intro he
  have hm : Check.eval σ (Horner.encode 2 [-1,1]) = 0 := by
    rw [Horner.encode_eval,he]
    norm_num [Horner.val]
  have hp := (ht.cons hm).identity symmetric_ok
  rw [Horner.encode_eval] at hp
  norm_num [Horner.val] at hp
  linear_combination hp
""")
    write("Eliminate", parts)
    return dense(q,y)


if __name__ == "__main__":
    seventh = eliminate()
