"""Produce exact clock eliminations and the finite comparison of two angles.

The normalized mother has residual factor 1 + (R-1-B)X + B X².
Its auxiliary has six coefficients.  All elimination identities are
checked in Lean, as is the characteristic-23 comparison.
"""
from ast import literal_eval

import sympy as sy
from flint import nmod_mat, nmod_poly

from generate168 import groups
from generate280 import OUT, certificate, doc, write
from linear import clear, lean_list
from reduction import sparse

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


def packed(grid):
    return lean_list([(1, [sum(int(c) << (6*i) for i,c in enumerate(row)) for row in grid])])


def compare(seventh):
    # Use the actual list as input. The kernel checks the Bezout identity
    # against Exact.angle, independently of this parsing step.
    text = (OUT / "Invariant.lean").read_text()
    angle = literal_eval(text.split("def angle : List ℤ := ")[1].splitlines()[0])
    p = 23
    u, v = nmod_poly(angle,p), nmod_poly(seventh,p)
    X = nmod_poly([0,1],p)
    n, m = u.degree(), v.degree()
    assert (n,m) == (14,18)
    # Invert U(XY) modulo U(X) and V(Y).
    a = nmod_mat(n*m,n*m,p)
    px = [X**i % u for i in range(2*n)]
    py = [X**i % v for i in range(m+n)]
    for i in range(n):
        for j in range(m):
            for k, z in enumerate(u):
                for l, w in enumerate(px[i+k]):
                    for h, t in enumerate(py[j+k]):
                        a[h*n+l,j*n+i] += w*t*z
    w = a.solve(nmod_mat(n*m,1,[1]+[0]*(n*m-1),p))
    grid = [[w[j*n+i,0] for i in range(n)] for j in range(m)]
    # Difference from the unit as a sum of two multiples.
    h = [nmod_poly([],p) for _ in range(n+m)]
    for j,row in enumerate(grid):
        for k,z in enumerate(u):
            h[j+k] += nmod_poly(row,p)*z*X**k
    h[0] -= 1
    q, g = zip(*(divmod(row,u) for row in h))
    q2 = []
    for i in range(n):
        col, rem = divmod(nmod_poly([row[i] for row in g],p),v)
        assert rem == 0
        q2.append(col)
    yrows = [[row[j] for row in q2] for j in range(n)]
    parts = doc("FivePair.Eliminate FivePair.Invariant Check.Lanes.Form Good.Horner",
                "The seventh power of a nonsymmetric ratio is impossible")
    parts[0] = parts[0].replace("[CharZero K] {σ : ℕ → K}", "").rstrip()+"\n"
    parts.append(f"""open Lanes

private def poly (t : Form) : List ℤ → Form
  | [] => 0
  | z::zs => .int z + t * poly t zs

private theorem eval_poly (e : Form.Env K) (t : Form) (l : List ℤ) :
    Form.eval e (poly t l) = Horner.val (Form.eval e t) l := by
  induction l with
  | nil => change ((0:ℤ):K) = 0; exact Int.cast_zero
  | cons z zs ih => simp only [poly,Form.eval_add,Form.eval_int,Form.eval_mul,ih,Horner.val]

private def mult : Form := .code {packed(grid)}
private def quoX : Form := .code {packed(q)}
private def quoY : Form := .code {packed(yrows)}

private theorem identity :
    Form.test 23 (1+quoX*poly .fst angle+quoY*poly .snd seventh
      -mult*poly (.fst*.snd) angle) = true := by decide +kernel

theorem disjoint [CharP K 23] (x y : K) (h : Horner.val x angle = 0)
    (g : Horner.val y seventh = 0) (k : Horner.val (x*y) angle = 0) : False := by
  have he := Form.verified (K := K) ⟨x,y,fun _ => 0⟩ (by decide) (by decide) identity
  simp [eval_poly,h,g,k] at he
  change ((1:ℤ):K) = 0 at he
  norm_num at he

open Good IsLocalRing in
theorem compare [CharZero K] {{x y : K}} (h : Horner.val x angle = 0)
    (g : Horner.val y seventh = 0) (k : Horner.val (x*y) angle = 0) : False := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 23)
  obtain ⟨u,hu,hu'⟩ := Horner.reduce_root (A := A) h (by
    norm_num [angle,Horner.val]
    intro hz
    rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 23] at hz
    revert hz
    decide +kernel)
  obtain ⟨v,hv,hv'⟩ := Horner.reduce_root (A := A) g (by
    norm_num [seventh,Horner.val]
    intro hz
    rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 23] at hz
    revert hz
    decide +kernel)
  exact disjoint u v hu' hv' ((Horner.red (hu.mul hv) angle).of_eq_zero k)
""")
    write("Compare", parts)


if __name__ == "__main__":
    compare(eliminate())
