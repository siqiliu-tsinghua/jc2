module

public import J2.DoubleSeven.Link

/-! # The squared offset ratio, including the case of two zero offsets -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {a b c d h r s u v w e l q t R U n x y : K}

namespace Extra

set_option maxHeartbeats 3600000 in
theorem CubicRows.ratio (g : CubicRows c d h u v w R U l t) (hd : d-h ≠ 0) :
    U*(u+c)^2 = R*(u+c-1)^2 := by
  have h₁ := g.one
  have h₂ := g.two
  have h₃ := g.link
  have h₄ := g.square
  unfold e110 at h₁
  unfold e211 at h₂
  unfold diff offset at h₃
  unfold e220 at h₄
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination (d-h)^2*h₄ -
    (d-h)^2*(2*c^2*d-2*c^2*h+2*c^2*v-2*c*d*u+c*d+2*c*h*u+5*c*h-2*c*v+6*c*w-2*d^2+4*d*h-4*d*v+
      3*d*u-3*d-2*h^2+4*h*v+h*u-3*w-2*l)*h₁ -
    (-4*c^3*d^2+8*c^3*d*h-4*c^3*h^2-4*c^2*d^2*u+8*c^2*d^2+8*c^2*d*h*u-12*c^2*d*h-
      4*c^2*h^2*u+4*c^2*h^2-2*c*d^3+6*c*d^2*h-2*c*d^2*v+4*c*d^2*u-4*c*d^2-6*c*d*h^2+
      4*c*d*h*v-8*c*d*h*u+2*c*d*l+2*c*h^3-2*c*h^2*v+4*c*h^2*u-2*c*h*l-2*d^3*u+2*d^3+
      6*d^2*h*u-4*d^2*h-6*d*h^2*u+2*d*h^2-2*d*h*v-2*d*h*u+2*d*h+2*d*u*l-2*d*R+2*d*U+
      2*h^3*u+2*h^2*v-2*h*u*l+2*h*l+2*h*R-2*h*U)*h₂ -
    (-6*c^2*d+6*c^2*h-2*c*d*u+8*c*d+2*c*h*u-4*c*h-2*d^2+4*d*h+2*d*u-2*d-2*h^2-
      2*l)*h₃

end Extra

end J2.DoubleSeven
