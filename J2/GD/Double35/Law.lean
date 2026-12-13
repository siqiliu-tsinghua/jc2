module

public import J2.GD.Double35.Shape

/-! # The fifth powers of the two double-point contributions -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u J v w x y a b t : K}

/-- A quadratic over the prime field for the normalized fifth power. -/
def Law (J u v : K) : Prop :=
  ∃ a : K, a^2-3*a+1029 = 0 ∧ 3472875*v^5*u^4 = 1024*a*J^3

theorem factor (ht : t^2-3*t+3 = 0) :
    3472875*(4*(t-1)/81)^5 = 1024*(37*t-54)*(5*t*(2*t-1)/729)^3 := by
  linear_combination -128000/387420489 *
    (296*t^5+12*t^4-3069*t^3+5831*t^2-4116*t+1029)*ht

theorem law (h : EndForm 3 5 2 3 A B u (3*J)) (hj : J ≠ 0) (hd : R.degree < 10)
    (hr : R.coeff 9 = v*B.coeff 10) (ht : B ∣ A^3-R) : Law J u v := by
  obtain ⟨f,_,term⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide)
    (q := 5) rfl
  obtain ⟨t,h₁,h₂,h₃⟩ := shape term hd hr ht
  refine ⟨37*t-54,by linear_combination 1369*h₁,?_⟩
  rw [h₂,h₃,mul_pow,mul_pow (u^8*_)]
  linear_combination u^24*(f.coeff 1^15)*factor h₁

theorem Law.ne (h : Law J u v) (hj : J ≠ 0) : v ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  rintro rfl
  simp [hj,hn] at he

theorem opposite (ha : a^2-3*a+1029 = 0) (hb : b^2-3*b+1029 = 0)
    (h : 64*a+b = 0) : False := by
  have he : b = -64*a := by linear_combination h
  rw [he] at hb
  have hh : a = 21609/64 := by linear_combination (hb-4096*ha)/12480
  rw [hh] at ha
  norm_num at ha

theorem Law.incompatible (hv : Law J (4*x^3*(x^2-y^2)^2) v)
    (hw : Law J (4*y^3*(y^2-x^2)^2) w) (hj : J ≠ 0) (he : y^2 = 2*x^2)
    (hc : v+w = 0) : False := by
  obtain ⟨a,ha,h₁⟩ := hv
  obtain ⟨b,hb,h₂⟩ := hw
  have h : (4*y^3*(y^2-x^2)^2)^4 = 64*(4*x^3*(x^2-y^2)^2)^4 := by
    rw [mul_pow,mul_pow,← pow_mul y,show y^12 = (y^2)^6 by ring,he]
    ring
  rw [h,show w = -v by linear_combination hc] at h₂
  apply opposite ha hb
  apply mul_left_cancel₀ (pow_ne_zero 3 hj)
  linear_combination -(64*h₁+h₂)/1024

end J2.GD.Double35
