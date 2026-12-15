module

public import J2.DoubleSeven.Tests

/-! # Eliminating the constant and linear terms of the exterior cubic -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {a b c d h r s u v w e l q t R U n x y : K}

namespace Extra

def diff (d h l : K) := (d-h)*l-d*h

def offset (c d h R U l : K) := (d-h)*(R-U)+d*h*(c-1)-h*l

def skew (d h R U l t n : K) :=
  n*diff d h l*U-(n-1)*diff d h l*R+l*(-d*U+d*h^2+h*R-h*d^2)+h*d*t+
    n*(n-1)*diff d h l*l

/-- Keeping the translated quadratic coefficient avoids dividing by the
difference of the two offsets, which could vanish. -/
structure CubicRows (c d h u v w R U l t : K) : Prop where
  one : e110 c d h u w = 0
  two : e211 c d h u v l = 0
  next : e212 c d h u v w R U l = 0
  square : e220 c d h u v w R U l = 0
  three : e313 c d h u v w R U l t = 0

variable (g : CubicRows c d h u v w R U l t)
include g

theorem CubicRows.link : (u+c)*diff d h l-offset c d h R U l = 0 := by
  have h₁ := g.one
  have h₂ := g.two
  have h₃ := g.next
  unfold e110 at h₁
  unfold e211 at h₂
  unfold e212 at h₃
  unfold diff offset
  linear_combination (d-h)*h₃+(d-h)^2*h₁-(c*d-c*h-d)*h₂

set_option maxHeartbeats 1200000 in
theorem CubicRows.cubic (hd : d-h ≠ 0) : skew d h R U l t (u+c) = 0 := by
  have h₁ := g.one
  have h₂ := g.two
  have h₃ := g.link
  have h₄ := g.three
  unfold e110 at h₁
  unfold e211 at h₂
  unfold diff offset at h₃
  unfold e313 at h₄
  refine (mul_eq_zero.mp (show (d-h)*skew d h R U l t (u+c) = 0 from ?_)).resolve_left hd
  unfold skew diff
  linear_combination h*d*(d-h)*h₄-h*d*(d-h)*(c*d-c*h-d)*h₁ -
    h*d*(-c^2*d+c^2*h+2*c*d-d^2+2*d*h-d-h^2-l)*h₂ -
    (-2*c*d*h-c*d*l+c*h*l+d*h-d*u*l+d*l+h*u*l)*h₃

end Extra

end J2.DoubleSeven
