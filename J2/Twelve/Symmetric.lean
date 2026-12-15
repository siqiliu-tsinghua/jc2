module

public import J2.Twelve.Positions
public import J2.GD.OrbitCubic.Symmetric

/-! # The three double-root orbit amplitudes cannot cancel -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial

open GD.OrbitCubic

variable {K : Type*} [Field K] [CharZero K] {a b c u v w x y z p q r t : K}

/-- Sum of (xy)²(x−y)⁴, in the coefficients of the monic cubic. -/
def pairSum (a b c : K) :=
  -2*a^5*c+a^4*b^2+20*a^3*b*c-8*a^2*b^3-9*a^2*c^2-
    48*a*b^2*c+16*b^4+54*b*c^2

omit [CharZero K] in
theorem symmetric (x y z : K) :
    pairSum (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) =
      (x*y)^2*(x-y)^4+(x*z)^2*(x-z)^4+(y*z)^2*(y-z)^4 := by
  unfold pairSum
  ring

theorem obstruction (h : Shape a b c) :
    pairSum a b c ^ 3 ≠ 27*c^4*delta a b c ^ 2 := by
  obtain ⟨ha,rfl,rfl⟩ := h
  have hd : delta a (5*a^2/8) (3*a^3/32) = -147*a^6/1024 := by unfold delta; ring
  have ht : pairSum a (5*a^2/8) (3*a^3/32) = 1323*a^8/4096 := by unfold pairSum; ring
  rw [hd,ht]
  intro he
  apply pow_ne_zero 24 ha
  linear_combination 1099511627776*he/37003705389

omit [CharZero K] in
theorem reduce (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u = x^2*(a*b)^4) (hv : v = y^2*(a*c)^4) (hw : w = z^2*(b*c)^4)
    (he : (u*v+u*w+v*w)^3 = 27*(u*v*w)^2) :
    ((x*y)^2*a^4+(x*z)^2*b^4+(y*z)^2*c^4)^3 = 27*(-(x*y*z))^4*((a*b*c)^2)^2 := by
  rw [hu,hv,hw] at he
  apply mul_left_cancel₀ (pow_ne_zero 12 (mul_ne_zero (mul_ne_zero ha hb) hc))
  linear_combination he

theorem no_sum (h : Shape (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ht : t ≠ 0)
    (hp : p^3*(x^2*((x-y)*(x-z))^4) = t)
    (hq : q^3*(y^2*((y-x)*(y-z))^4) = t)
    (hr : r^3*(z^2*((z-x)*(z-y))^4) = t) (hs : p+q+r = 0) : False := by
  apply obstruction h
  rw [(elementary x y z).1,symmetric]
  exact reduce (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz) (sub_ne_zero.mpr hyz)
    rfl (by ring) (by ring) (cubes ht hp hq hr hs)

end J2.Twelve
