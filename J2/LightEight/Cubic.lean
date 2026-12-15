module

public import J2.LightEight.Direction

/-! # Seven moments of the third centered row -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

def axis (w : K) := X-C w

def row₃ (w : K) (F G H : K[X]) :=
  var₃ F G H+3*mid w*var₂ F G+mid w^3

theorem Agree.short (o : Agree w b t E F G H x y) : (row₃ w F G H).natDegree ≤ 7 := by
  unfold row₃
  compute_degree
  all_goals have := o.variance; have := o.skew; have := mid_degree w; omega

theorem Agree.row_at (o : Agree w b t E F G H x y) (z : K) (hz : z = 0 ∨ z = 1) :
    (row₃ w F G H).eval z = y*(mid w).eval z^3 := by
  rcases hz with rfl|rfl <;>
    simp [row₃,var₃,var₂,mid,o.zero,o.one,o.second₀,o.second₁,o.third₀,o.third₁] <;> ring

def rem21 (w b : K) (E B : K[X]) :=
  let A := span K*E
  axis w*(A*B)-C b*span K^2*B

def rem32 (w b : K) (E B : K[X]) :=
  0-2*C b*span K^2*axis w*(B-span K*E*mid w)

def rem43 (w b : K) (E B : K[X]) :=
  0-axis w^3*(span K*E)*(B-span K*E*mid w)-3*C b*span K^2*axis w^2*B

def remX (w b t : K) (E B : K[X]) :=
  0-axis w^2*(span K*E)*(B-span K*E*mid w)-2*C b*span K^2*axis w*B-C t*span K*axis w*(B-span K*E*mid w)

def remY (w t : K) (E B : K[X]) :=
  0-2*axis w^2*(span K*E)*B-2*C t*span K*axis w*B

/-- The first six equations determine the cubic. The last one restricts the parameters. -/
structure Cubic (w b t : K) (E B D : K[X]) (answer : K) : Prop where
  high : ∀ i < 2, rho 5 (axis w^(2+i)*D+axis w^(1+i)*rem21 w b E B) = 0
  middle : ∀ i < 2, rho 4 (axis w^(2+i)*D+axis w^i*rem32 w b E B) = 0
  low : rho 3 (axis w^3*D+rem43 w b E B) = 0
  mixed : rho 3 (axis w^2*D+remX w b t E B) = 0
  extra : rho 2 (axis w^2*D+remY w t E B) = answer

end J2.LightEight
