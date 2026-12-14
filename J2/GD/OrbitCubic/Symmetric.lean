module

public import J2.GD.OrbitCubic.Positions

/-! # The symmetric obstruction to cancellation across three fourfold orbits -/

@[expose] public section
noncomputable section
namespace J2.GD.OrbitCubic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {a b c : K}

/-- The discriminant of X³ + a X² + b X + c. -/
def delta (a b c : K) :=
  a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c

/-- The sum of (xy)³(x−y)⁴ over the three unordered pairs of roots. -/
def invariant (a b c : K) :=
  -3*a^5*b*c + a^4*b^3 - 5*a^4*c^2 + 28*a^3*b^2*c - 8*a^2*b^4 +
  6*a^2*b*c^2 - 64*a*b^3*c - 27*a*c^3 + 16*b^5 + 72*b^2*c^2

omit [CharZero K] in
theorem elementary (x y z : K) :
    delta (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) = ((x-y)*(x-z)*(y-z))^2 ∧
    invariant (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)) =
      (x*y)^3*(x-y)^4+(x*z)^3*(x-z)^4+(y*z)^3*(y-z)^4 := by
  unfold delta invariant
  constructor <;> ring

theorem obstruction (h : Shape a b c) :
    invariant a b c ^ 3 ≠ 27*c^6*delta a b c ^ 2 := by
  obtain ⟨w,ha,rfl,rfl,hw⟩ := h
  have hd : delta a (a^2*(4*w+5)/24) (a^3*w/24) = a^6*5*(7-16*w)/4608 := by
    unfold delta
    linear_combination a^6*(-w/432-1/13824)*hw
  have ht : invariant a (a^2*(4*w+5)/24) (a^3*w/24) = a^10*25*(13*w-5)/36864 := by
    unfold invariant
    linear_combination a^10*(w^3/3888+5*w^2/20736+127*w/331776+725/995328)*hw
  rw [hd,ht]
  intro he
  have hx : 225*(14153264*w-5486195)/512 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 30 ha)
    linear_combination 150289495621632/25*he -
      a^30*(-32*w^6-36*w^5-465*w^4/8-375*w^3/4-9675*w^2/64+4117425*w/8+
        222878775/512)*hw
  have hy : w = 5486195/14153264 := by linear_combination 512/(225*14153264)*hx
  rw [hy] at hw
  norm_num at hw

variable {u v w x y z p q r t : K}

omit [CharZero K] in
theorem cubes (ht : t ≠ 0) (hu : p^3*u = t) (hv : q^3*v = t) (hw : r^3*w = t)
    (hs : p+q+r = 0) : (u*v+u*w+v*w)^3 = 27*(u*v*w)^2 := by
  have h₁ : t*(u*v+u*w+v*w) = (p^3+q^3+r^3)*(u*v*w) := by
    linear_combination -v*w*hu-u*w*hv-u*v*hw
  have h₂ : p^3+q^3+r^3 = 3*p*q*r := by
    linear_combination (p^2+q^2+r^2-p*q-q*r-p*r)*hs
  have h₃ : p^3*q^3*r^3*(u*v*w) = t^3 := by
    rw [show p^3*q^3*r^3*(u*v*w) = (p^3*u)*(q^3*v)*(r^3*w) by ring,hu,hv,hw]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  rw [← mul_pow,h₁,h₂]
  linear_combination 27*(u*v*w)^2*h₃

omit [CharZero K] in
theorem reduce (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u = x^3*(a*b)^4) (hv : v = y^3*(a*c)^4) (hw : w = z^3*(b*c)^4)
    (he : (u*v+u*w+v*w)^3 = 27*(u*v*w)^2) :
    ((x*y)^3*a^4+(x*z)^3*b^4+(y*z)^3*c^4)^3 = 27*(-(x*y*z))^6*((a*b*c)^2)^2 := by
  rw [hu,hv,hw] at he
  apply mul_left_cancel₀ (pow_ne_zero 12 (mul_ne_zero (mul_ne_zero ha hb) hc))
  linear_combination he

theorem no_sum (h : Shape (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z)))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ht : t ≠ 0)
    (hp : p^3*(x^3*((x-y)*(x-z))^4) = t)
    (hq : q^3*(y^3*((y-x)*(y-z))^4) = t)
    (hr : r^3*(z^3*((z-x)*(z-y))^4) = t) (hs : p+q+r = 0) : False := by
  apply obstruction h
  rw [(elementary x y z).1,(elementary x y z).2]
  exact reduce (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz) (sub_ne_zero.mpr hyz)
    rfl (by ring) (by ring) (cubes ht hp hq hr hs)

end J2.GD.OrbitCubic
