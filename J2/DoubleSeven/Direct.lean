module

public import J2.DoubleSeven.Evaluate
public import J2.DoubleSeven.Mirror

/-! # Simplifying the last moment with the skew and step equations -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

variable {K : Type*} [Field K] {B : ValuationSubring K} {i j : Fin 5}
    {p ν p' ν' h r s u v k x y w₀ w₁ A t e l q n : K}
    {r' s' u' v' h' k' : ResidueField B}

theorem reflect [CharZero K] (c : Coupled (-1) r s r s x x l q t w₀ w₁)
    (hr : 11*r-21 ≠ 0) : q = -t/2 := by
  have hw : w₀ = w₁ := by
    apply mul_left_cancel₀ hr
    rw [c.first,c.other,start₀,start₁,gap₂]
    norm_num
    ring
  subst w₁
  have h := c.left
  have g := c.right
  unfold tilt₀ start₀ gap₂ at h
  unfold tilt₁ start₁ gap₂ at g
  norm_num at h g
  unfold response₁ at h g
  linear_combination (h+g)/2

variable {d a b : K}

theorem CubicRows.centered [CharZero K]
    (g : CubicRows (1/2) d (-d) 0 a b (d^2*(r-1)) (d^2*(r-1)) (d^2*l) (d^3*t))
    (hd : d ≠ 0) : b = 0 ∧ a = -2*d-1/4-d*l/2 := by
  have hb := g.one
  have ha := g.two
  unfold e110 at hb
  unfold e211 at ha
  constructor
  · linear_combination -hb
  apply mul_left_cancel₀ hd
  linear_combination ha/2

theorem Linked.direct [CharZero K] (g : Linked (-1) r r x y e l t (-1) A n)
    (hd : d ≠ 0) (he : d*e = 1)
    (hw : Balanced.expr d (-2*d-1/4-d*l/2) (d^2*(r-1)) (d^2*l)
      (d^3*(s-3*r+2)) (d^3*t) = 0) :
    t+(4*r-6)*l+16*r-8*s-8 = 0 := by
  have ha : d*A = d*l+1/2 := by linear_combination (d*g.step+he)/2
  have hs := g.skew
  unfold slopeSkew at hs
  unfold Balanced.expr at hw
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8:K) ≠ 0) (pow_ne_zero 3 hd))
  linear_combination hw-4*d^3*(4*d*l+16*d-3)*hs+4*d^2*(4*d*l+16*d-3)*(4*r-4-l)*ha

end Extra

end J2.DoubleSeven
