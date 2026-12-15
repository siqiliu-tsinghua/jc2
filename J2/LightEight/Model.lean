module

public import J2.LightEight.Evaluate

/-! # Explicit cubic with the prescribed endpoint values -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

def inner (w b e g x y : K) :=
  let m := gap w
  let n := prod w
  let c := x^2-y
  C (b*(b-e))*mid w^5+C (m*b*(e-b-g))*mid w^4+
    C (b*(m^2*g+n*(b-e+2*g)+2*x))*mid w^3-
    C (3*m*n*b*g)*mid w^2+
    C (n^2*g*(e+2*b+g)+2*n*x*g+c)*mid w+C (m*c)

def model (w b e g x y : K) :=
  C y*mid w^3+span K*inner w b e g x y

def defect (w e g x y : K) :=
  (prod w-gap w^2)*(x^2-y)-prod w^3*g*(e+g)

theorem model_degree (w b e g x y : K) : (model w b e g x y).natDegree ≤ 7 := by
  unfold model inner
  dsimp only
  compute_degree
  all_goals have := mid_degree w; have := span_degree (K := K); omega

theorem model_at (w b e g x y z : K) (hz : z = 0 ∨ z = 1) :
    (model w b e g x y).eval z = y*(mid w).eval z^3 := by
  rcases hz with rfl|rfl <;> simp [model,span]

namespace MomentAt

theorem cube (Z : K[X]) : Z^3 = Z*(Z*Z) := by ring
theorem four (Z : K[X]) : Z^4 = Z*(Z*(Z*Z)) := by ring
theorem five (Z : K[X]) : Z^5 = Z*(Z*(Z*(Z*Z))) := by ring

end MomentAt

end J2.LightEight
