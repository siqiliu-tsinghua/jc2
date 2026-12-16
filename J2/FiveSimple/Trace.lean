module

public import J2.FiveSimple.Obstruction

/-! # Symmetric trace of three normalized residues -/

@[expose] public section
noncomputable section
namespace J2.FiveSimple
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f L S T : K[X]} {a b c x y z : K}
variable {p q r u v w : K}

open GD.OrbitCubic (delta)

omit [CharZero K] in
private theorem quartic (x y z : K) :
    ((x+y+z)^2-x^2-y^2-z^2)^2-4*(x^2*y^2+x^2*z^2+y^2*z^2) =
      8*x*y*z*(x+y+z) := by ring

omit [CharZero K] in
/-- Eliminate the signs of the three square roots, keeping only the
    elementary symmetric functions of the normalized reciprocal slopes. -/
theorem trace_zero (hs : p+q+r = -1) (ht : x+y+z = -1)
    (hx : 5*x^2 = p^3) (hy : 5*y^2 = q^3) (hz : 5*z^2 = r^3) :
    tracePoly (p*q+p*r+q*r) (p*q*r) = 0 := by
  have h₁ : 6-3*(p*q+p*r+q*r)-3*(p*q*r) = 5*(1-x^2-y^2-z^2) := by
    linear_combination hx + hy + hz +
      ((p+q+r)^2-(p+q+r)+1-3*(p*q+p*r+q*r))*hs
  have h₂ : (p*q+p*r+q*r)^3+3*(p*q+p*r+q*r)*(p*q*r)+3*(p*q*r)^2 =
      25*(x^2*y^2+x^2*z^2+y^2*z^2) := by
    rw [show 25*(x^2*y^2+x^2*z^2+y^2*z^2) =
      (5*x^2)*(5*y^2)+(5*x^2)*(5*z^2)+(5*y^2)*(5*z^2) by ring,hx,hy,hz]
    linear_combination 3*(p*q+p*r+q*r)*(p*q*r)*hs
  have h₃ : (p*q*r)^3 = 125*x^2*y^2*z^2 := by
    rw [mul_pow,mul_pow,← hx,← hy,← hz]
    ring
  have hq := quartic x y z
  rw [ht,show (-1:K)^2 = 1 by ring] at hq
  unfold tracePoly
  rw [h₁,h₂,h₃,show (5*(1-x^2-y^2-z^2))^2-4*(25*(x^2*y^2+x^2*z^2+y^2*z^2)) =
    25*((1-x^2-y^2-z^2)^2-4*(x^2*y^2+x^2*z^2+y^2*z^2)) by ring,hq]
  ring

theorem no_trace (h : Shape a b c) (hc : c ≠ 0) (hd : delta a b c ≠ 0)
    (h₁ : u+v+w = total a b c) (h₂ : u*v+u*w+v*w = -delta a b c)
    (h₃ : u*v*w = c*delta a b c) (hs : x+y+z = -1)
    (hx : 5*u^3*x^2 = c^3) (hy : 5*v^3*y^2 = c^3) (hz : 5*w^3*z^2 = c^3) : False := by
  have hm := h₃.trans_ne (mul_ne_zero hc hd)
  obtain ⟨huv,hw⟩ := mul_ne_zero_iff.mp hm
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp huv
  have he : c/u+c/v+c/w = -1 := by
    field_simp
    linear_combination c*h₂+h₃
  apply obstruction h hd (u := c/u*(c/v)+c/u*(c/w)+c/v*(c/w)) (v := c/u*(c/v)*(c/w))
  · field_simp
    linear_combination c*delta a b c*h₁-total a b c*h₃
  · field_simp
    linear_combination -h₃
  apply trace_zero he hs
  · field_simp
    linear_combination hx
  · field_simp
    linear_combination hy
  · field_simp
    linear_combination hz

theorem no_sum (h : Shape (-(x+y+z)) (x*y+x*z+y*z) (-(x*y*z))) (hc : -(x*y*z) ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hs : u+v+w = -1)
    (hx : 5*(x*((x-y)*(x-z)))^3*u^2 = (-(x*y*z))^3)
    (hy : 5*(y*((y-x)*(y-z)))^3*v^2 = (-(x*y*z))^3)
    (hz : 5*(z*((z-x)*(z-y)))^3*w^2 = (-(x*y*z))^3) : False := by
  refine no_trace h hc ?_ ?_ ?_ ?_ hs hx hy hz
  · rw [(GD.OrbitCubic.elementary x y z).1]
    simp [sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxz,sub_ne_zero.mpr hyz]
  · unfold total; ring
  · unfold delta; ring
  · unfold delta; ring

end J2.FiveSimple
