"""Generate the scalar GD computations for the eight cubic orbits.

The auxiliary cubic l is normalized at 0.  Its coefficients x, y, z have
weights 1, 2, 3.  The second balance equation and the jet equation solve
for g and f in this order.  Rows 6 through 9 then yield two polynomial
identities in weight 11.  Lean checks every scalar identity in characteristic
zero, independently of the row reduction here.
"""
from pathlib import Path
import sympy as s

out = Path(__file__).resolve().parents[2] / "J2" / "EightCycles"
x, y, z, u = s.symbols("x y z u")
f, g, L = [s.Integer(1)], [s.Integer(1)], [1, x, y, z]
for i in range(1, 9):
    h = sum((13 + j - 3*(i-j))*L[j]*g[i-j] for j in range(1, min(i, 3)+1) if i-j < 6)
    k = sum((5*j - 3*i)*f[j]*g[i-j] for j in range(1, i) if i-j < 6)
    if i <= 5:
        g.append(s.factor((13*k + 2*i*h)/(i*(13+6*i))))
        h += (13-3*i)*g[i]
    f.append(s.factor(h/13))

eq = {i: s.expand(sum((5*j - 3*i)*f[j]*g[i-j] for j in range(1, 9) if 0 <= i-j <= 5))
      for i in range(6, 10)}
rows = {i: s.Poly(v, x, y, z).primitive() for i, v in eq.items()}


def mons(d):
    return [x**(d-2*i-3*j)*y**i*z**j
            for j in range(d//3+1) for i in range((d-3*j)//2+1)]


def cert(target):
    labels = [(i, m) for i in rows for m in mons(11-i)]
    polynomials = [m*rows[i][1] for i, m in labels] + [s.Poly(target, x, y, z)]
    matrix = s.Matrix([[p.coeff_monomial(m) for p in polynomials] for m in mons(11)])
    echelon, pivots = matrix.rref()
    weights = dict.fromkeys(rows, s.Integer(0))
    for i, j in enumerate(pivots):
        n, m = labels[j]
        weights[n] += m*echelon[i, -1]
    assert s.expand(sum(w*rows[i][1].as_expr() for i, w in weights.items()) - target) == 0
    return weights


def text(p):
    return str(p).replace("**", "^").replace(" ", "")


def save(name, dep, title, body):
    (out / (name + ".lean")).write_text(f"""module

public import J2.EightCycles.{dep}

/-! # {title} -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD

variable {{K : Type*}} [Field K] [CharZero K] {{f g l : Polynomial K}} {{x y z u : K}}

{body.strip()}

end J2.EightCycles
""")


def preliminary():
    body = ["structure Solved (f g : K[X]) (x y z : K) : Prop where"]
    names = []
    proof = ["""
set_option maxHeartbeats 2400000 in
theorem System.solve (h : System f g l) :
    Solved f g (l.coeff 1) (l.coeff 2) (l.coeff 3) := by
  let x := l.coeff 1
  let y := l.coeff 2
  let z := l.coeff 3
  have hl (j : ℕ) (hj : 3 < j) : l.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (h.low.trans_lt hj)
  have hg (j : ℕ) (hj : 5 < j) : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (h.dg.trans_lt hj)"""]
    for i in range(1, 9):
        rules = ["Finset.sum_range_succ", "h.data.g0", "h.data.l0",
                 "show l.coeff 1 = x from rfl", "show l.coeff 2 = y from rfl",
                 "show l.coeff 3 = z from rfl", "hg", "hl", *names]
        proof.append(f"  have e{i} := h.row {i}")
        if i <= 5:
            proof.append(f"  have t{i} := h.jet.recurrence {i} (by decide)")
        proof.append("  norm_num [coeff_product,radial_coeff," + ",\n    ".join(rules[:6]) + ",\n    " +
                     ",".join(rules[6:]) + f"] at e{i}" + (f" t{i}" if i <= 5 else ""))
        if i <= 5:
            line = f"g{i} : g.coeff {i} = {text(g[i])}"
            body.append("  " + line)
            proof.append(f"  have {line} := by\n    linear_combination (13*t{i}-{2*i}*e{i})/{i*(13+6*i)}")
            proof.append(f"  rw [g{i}] at e{i}")
            names.append(f"g{i}")
        line = f"f{i} : f.coeff {i} = {text(f[i])}"
        body.append("  " + line)
        proof.append(f"  have {line} := by\n    linear_combination -e{i}/13")
        names.append(f"f{i}")
    proof.append("  exact ⟨" + ",".join(names) + "⟩")
    save("Solve", "Balance", "Triangular solution for the two reversed polynomials",
         "\n".join(body + proof))


preliminary()

def equations():
    body = ["structure Rows (x y z : K) : Prop where"]
    for i, (_, p) in rows.items():
        body.append(f"  e{i} : {text(p.as_expr())} = 0")
    body.append("""
set_option maxHeartbeats 2800000 in
theorem Solved.rows (h : Solved f g x y z) (jet : Jet 2 3 13 f g)
    (df : f.natDegree = 8) (dg : g.natDegree = 5) : Rows x y z := by
  have hf (j : ℕ) (hj : 8 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg (j : ℕ) (hj : 5 < j) : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,jet.value]
  constructor""")
    for i, (c, _) in rows.items():
        body.append(f"""  · have e := jet.recurrence {i} (by decide)
    norm_num [Finset.sum_range_succ,h₀,hf,hg,h.f1,h.f2,h.f3,h.f4,h.f5,
      h.f6,h.f7,h.f8,h.g1,h.g2,h.g3,h.g4,h.g5] at e
    linear_combination -{c.q}*e/{c.p}""")
    save("Rows", "Solve", "Four scalar equations from the vanishing jet coefficients", "\n".join(body))


def eliminate():
    body = ["""theorem Rows.nonzero (h : Rows x y z) (hz : z ≠ 0) : x ≠ 0 := by
  rintro rfl
  have h₁ := h.e6
  have h₂ := h.e7
  norm_num [hz] at h₁ h₂
  subst y
  norm_num [hz] at h₁"""]
    targets = [("linear", 960260*z - 555579*x*y + 142317*x**3, 8),
               ("quadratic", 6385729*y**2 - 4055474*x*x*y + 684061*x**4, 7)]
    for name, p, d in targets:
        body.append(f"""
set_option maxHeartbeats 1600000 in
theorem Rows.{name} (h : Rows x y z) (hx : x ≠ 0) :
    {text(p)} = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero {d} hx)
  linear_combination""")
        weights = cert(p*x**d)
        body.append("    " + " +\n    ".join(f"({text(s.factor(r))})*h.e{i}" for i,r in weights.items() if r))
    save("Eliminate", "Rows", "Two weight-eleven combinations reduce the parameters to a quadratic",
         "\n".join(body))


equations()
eliminate()

def parametrization():
    Y = (810*u + 5617)/17689
    Z = s.expand((555579*Y - 142317)/960260)
    body = ["""def line : ℕ → ℕ × ℤ × ℕ"""]
    proof = []
    for i, fi in enumerate(f):
        val = s.expand(fi.subs({x: 1, y: Y, z: Z}))
        fac, rem = s.div(val, u**2+3, u)
        num, den = s.fraction(s.together(rem))
        body.append(f"  | {i} => ⟨{num.coeff(u)},{num.subs(u, 0)},{den}⟩")
        if i:
            code = f"  · rw [h.f{i}" + (",hy" if i >= 2 else "") + (",hz" if i >= 3 else "") + "]"
            proof.append(code + "\n    norm_num [value,line]")
            if fac != 0:
                proof.append(f"    linear_combination x^{i}*({text(s.factor(fac))})*hu")
            else:
                proof.append("    ring")
    body.append("""  | _ => ⟨0,0,1⟩

def value (u : K) (i : ℕ) : K :=
  ((line i).1*u+(line i).2.1)/(line i).2.2

theorem Rows.label (h : Rows x y z) (hx : x ≠ 0) :
    ∃ u : K, u^2+3 = 0 ∧ y = x^2*((810*u+5617)/17689) ∧
      z = x^3*((124659*u+167103)/4705274) := by
  let u := (17689*y-5617*x^2)/(810*x^2)
  have hy : y = x^2*((810*u+5617)/17689) := by
    dsimp [u]
    field_simp
    ring
  have hv := h.linear hx
  have ht := h.quadratic hx
  rw [hy] at hv ht
  refine ⟨u,?_,hy,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    linear_combination 49*ht/656100
  · linear_combination hv/960260

set_option maxHeartbeats 1000000 in
theorem Solved.coefficients (h : Solved f g x y z) (hf : f.coeff 0 = 1)
    (hu : u^2+3 = 0) (hy : y = x^2*((810*u+5617)/17689))
    (hz : z = x^3*((124659*u+167103)/4705274)) :
    ∀ i ≤ 8, f.coeff i = x^i*value u i := by
  intro i hi
  interval_cases i
  · norm_num [hf,value,line]""")
    body.extend(proof)
    body.append("""
theorem parameters (h : Jet 2 3 13 f g) (hf : f.natDegree = 8) (hg : g.natDegree ≤ 5) :
    ∃ x u : K, x ≠ 0 ∧ u^2+3 = 0 ∧ ∀ i ≤ 8, f.coeff i = x^i*value u i := by
  obtain ⟨l,s⟩ := system h hf hg
  have r := s.solve.rows h hf s.dg
  have hx := r.nonzero s.top
  obtain ⟨u,hu,hy,hz⟩ := r.label hx
  exact ⟨_,u,hx,hu,s.solve.coefficients s.data.f0 hu hy hz⟩""")
    save("Label", "Eliminate", "Two conjugate degree-eight polynomials up to a common scale",
         "\n".join(body))


parametrization()
