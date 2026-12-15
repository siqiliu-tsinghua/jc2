module

public import J2.LightEight.Unique
public import J2.LightEight.High
public import J2.LightEight.Middle
public import J2.LightEight.Corrected

/-! # Complete solution of the weighted moment equations for the three groups -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

theorem model_ok (w b e g x y : K) :
    Cubic w b (tau w e b g x) (lineE w e g) (quad w b x g) (model w b e g x y)
      (defect w e g x y) := by
  refine ⟨?_,?_,lo _ _ _ _ _ _,mx _ _ _ _ _ _,ex _ _ _ _ _ _⟩
  · intro i hi
    interval_cases i
    · simpa using hi₀ w b e g x y
    exact hi₁ _ _ _ _ _ _
  · intro i hi
    interval_cases i
    · simpa using med₀ w b e g x y
    simpa using med₁ w b e g x y

def tail₂ (w b g : K) := C (prod w*g)+C b*mid w^2
def tail₃ (w b e g x y : K) := inner w b e g x y-3*mid w*tail₂ w b g

structure Solution (w b e g x y : K) (F G H : K[X]) : Prop where
  left : w-1 ≠ 0
  right : w ≠ 0
  split : gap w = 0 ∨ prod w = -1
  first : F = mid w+span K*lineE w e g
  second : var₂ F G = C (x-1)*mid w^2+span K*tail₂ w b g
  third : var₃ F G H = C (y-3*x+2)*mid w^3+span K*tail₃ w b e g x y
  constraint : defect w e g x y = 0

theorem Agree.solve (o : Agree w b t E F G H x y) : ∃ e g, Solution w b e g x y F G H := by
  obtain ⟨g,hg⟩ := o.panel
  obtain ⟨e,he,ht⟩ := o.direction hg
  have hc := o.cubic_data
  rw [hg,ht,he] at hc
  obtain ⟨hd,hz⟩ := hc.unique (model_ok _ _ _ _ _ _) o.short (model_degree _ _ _ _ _ _)
    ((o.row_at 0 (.inl rfl)).trans (model_at _ _ _ _ _ _ 0 (.inl rfl)).symm)
    ((o.row_at 1 (.inr rfl)).trans (model_at _ _ _ _ _ _ 1 (.inr rfl)).symm)
  have hq : var₂ F G = C (x-1)*mid w^2+span K*tail₂ w b g := by
    rw [row₂,quad] at hg
    rw [map_sub,map_one,tail₂]
    linear_combination hg
  refine ⟨e,g,o.left,o.right,o.split,by rw [o.mean,he],hq,?_,hz.symm⟩
  rw [row₃,model,hq,map_sub,map_one] at hd
  rw [tail₃,map_add,map_sub,map_mul,map_ofNat,map_ofNat]
  linear_combination hd

end J2.LightEight
