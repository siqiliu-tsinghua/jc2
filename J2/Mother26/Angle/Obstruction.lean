module

public import J2.Check.Packed

/-! # Eliminating four parameters from the five moment equations

All divisions are cleared before reduction. In particular neither of
the first two moments nor the determinant of the next two rows has to
be a unit in the residue field. -/

@[expose] public section
namespace J2.Mother26.Angle

section
variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def eliminate (b c d e x y z : R) :=
  let k := c*c+b*x
  let u := c*x-b*y
  let v := c*y+x*x
  k*k*z + (↑(2:ℕ):R)*u*k*(y-e) + (u*u+(↑(2:ℕ):R)*v*k)*(x-d)
    - (↑(4:ℕ):R)*u*v*c - (↑(2:ℕ):R)*v*v*b

def constraint (r s a b c d e f : R) :=
  let m := a*b
  let n := (↑(21:ℕ):R)*m
  let u := (↑(4:ℕ):R)*r*b*b
  let v := (r+s)*a*c
  let h₂ := m*(r+(↑(2:ℕ):R)*s)*d + (u-(↑(2:ℕ):R)*v)*c
  let h₃ := m*(r+(↑(3:ℕ):R)*s)*e + ((↑(2:ℕ):R)*u-(↑(3:ℕ):R)*v)*d
  let h₄ := m*(r+(↑(4:ℕ):R)*s)*f + ((↑(3:ℕ):R)*u-(↑(4:ℕ):R)*v)*e
  eliminate (n*b) (n*c) (n*d) (n*e) (h₂-n*d) (h₃-n*e) (h₄-(↑(2:ℕ):R)*n*f)

def obstruction (x a b c d e f : R) :=
  constraint ((↑(0:ℕ):R)-(↑(7:ℕ):R)*((↑(1:ℕ):R)+x)) ((↑(14:ℕ):R)-(↑(4:ℕ):R)*x)
    a b ((↑(4:ℕ):R)*c) ((↑(16:ℕ):R)*d) ((↑(64:ℕ):R)*e) ((↑(256:ℕ):R)*f)

end

/-- One argument for change of coefficients, also used by the integer checker. -/
structure Compatible {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S] (p : R → S → Prop) : Prop where
  nat : ∀ i : ℕ, p i i
  add : ∀ {a b c d}, p a c → p b d → p (a+b) (c+d)
  sub : ∀ {a b c d}, p a c → p b d → p (a-b) (c-d)
  mul : ∀ {a b c d}, p a c → p b d → p (a*b) (c*d)

section
variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S] {p : R → S → Prop}

theorem Compatible.map_eliminate (h : Compatible p) {b c d e x y z : R} {B C D E X Y Z : S}
    (hb : p b B) (hc : p c C) (hd : p d D) (he : p e E)
    (hx : p x X) (hy : p y Y) (hz : p z Z) :
    p (eliminate b c d e x y z) (eliminate B C D E X Y Z) := by
  have hk := h.add (h.mul hc hc) (h.mul hb hx)
  have hu := h.sub (h.mul hc hx) (h.mul hb hy)
  have hv := h.add (h.mul hc hy) (h.mul hx hx)
  unfold eliminate
  repeat' first | assumption | apply h.add | apply h.sub | apply h.mul | apply h.nat

theorem Compatible.map_constraint (h : Compatible p) {r s a b c d e f : R} {u v A B C D E F : S}
    (hr : p r u) (hs : p s v) (ha : p a A) (hb : p b B) (hc : p c C)
    (hd : p d D) (he : p e E) (hf : p f F) :
    p (constraint r s a b c d e f) (constraint u v A B C D E F) := by
  unfold constraint
  apply h.map_eliminate
  all_goals repeat' first | assumption | apply h.add | apply h.sub | apply h.mul | apply h.nat

theorem Compatible.map (h : Compatible p) {x a b c d e f : R} {y A B C D E F : S}
    (hx : p x y) (ha : p a A) (hb : p b B) (hc : p c C)
    (hd : p d D) (he : p e E) (hf : p f F) :
    p (obstruction x a b c d e f) (obstruction y A B C D E F) := by
  unfold obstruction
  apply h.map_constraint
  all_goals repeat' first | assumption | apply h.add | apply h.sub | apply h.mul | apply h.nat

end

variable {K : Type*} [CommRing K]

private theorem eliminate_scale (t b c d e x y z : K) :
    eliminate (t^20*b) (t^21*c) (t^22*d) (t^23*e) (t^22*x) (t^23*y) (t^24*z) =
      t^108 * eliminate b c d e x y z := by
  unfold eliminate
  ring

private theorem constraint_scale (t r s a b c d e f : K) :
    constraint r s (t^6*a) (t^7*b) (t^8*c) (t^9*d) (t^10*e) (t^11*f) =
      t^108 * constraint r s a b c d e f := by
  unfold constraint
  rw [← eliminate_scale]
  dsimp only
  congr 1 <;> ring

theorem obstruction_scale (t x a b c d e f : K) :
    obstruction x (t^6*a) (t^7*b) (t^8*c) (t^9*d) (t^10*e) (t^11*f) =
      t^108 * obstruction x a b c d e f := by
  unfold obstruction
  rw [← constraint_scale]
  congr 1 <;> ring

/-- The last three moments, with their common scalar denominator cleared. -/
def second (r s T C c d : K) := (r+2*s)*d-21*(5*T+2*C)*c
def third (r s T C d e : K) := (r+3*s)*e-21*(7*T+3*C)*d
def fourth (r s T C e f : K) := (r+4*s)*f-21*(9*T+4*C)*e

structure Five (r s a b c d e f T C γ η : K) : Prop where
  row₀ : 4*r*b = 21*T*a
  row₁ : (r+s)*c = 21*(3*T+C)*b
  row₂ : second r s T C c d - 21*d = γ*(21*c) + η*(21*b)
  row₃ : third r s T C d e - 21*e = η*(21*c) - γ*(second r s T C c d - 21*d)
  row₄ : fourth r s T C e f - 42*f + 2*γ*(third r s T C d e - 42*e) +
    (γ^2+2*η)*(second r s T C c d - 42*d) - 84*γ*η*c - 42*η^2*b = 0

private theorem eliminate_zero {b c d e x y z γ η : K}
    (hx : x = γ*c + η*b) (hy : y = η*c - γ*x)
    (hz : z + 2*γ*(y-e) + (γ^2+2*η)*(x-d) - 4*γ*η*c - 2*η^2*b = 0) :
    eliminate b c d e x y z = 0 := by
  have hu : c*x-b*y = γ*(c*c+b*x) := by linear_combination c*hx-b*hy
  have hv : c*y+x*x = η*(c*c+b*x) := by linear_combination c*hy+x*hx
  unfold eliminate
  dsimp only
  rw [hu,hv]
  push_cast
  linear_combination (c*c+b*x)^2*hz

theorem Five.zero {r s a b c d e f T C γ η : K} (h : Five r s a b c d e f T C γ η) :
    constraint r s a b c d e f = 0 := by
  have hu : 4*r*b*b = a*b*(21*T) := by linear_combination b*h.row₀
  have hv : (r+s)*a*c = a*b*(21*(3*T+C)) := by linear_combination a*h.row₁
  unfold constraint
  dsimp only
  push_cast
  rw [hu,hv]
  apply eliminate_zero (γ := γ) (η := η)
  · have hh := h.row₂
    unfold second at hh
    linear_combination a*b*hh
  · have hh := h.row₃
    unfold second third at hh
    linear_combination a*b*hh
  have hh := h.row₄
  unfold second third fourth at hh
  linear_combination a*b*hh

end J2.Mother26.Angle
