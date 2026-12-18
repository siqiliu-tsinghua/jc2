module

public import J2.Orbit360.FiveEightShape

/-! # The normalized residue and its obstruction on two orbits -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial GD

namespace FiveEight
variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u J v w x y a b t : K}

/-- A quadratic over the prime field for the normalized fifth power. -/
def Law (J u v : K) : Prop :=
  ∃ a : K, 6133248000*a^2-581546112*a+20588575 = 0 ∧ v^5*u^4 = a*J^3

theorem factor (ht : 3*t^2-6*t+5 = 0) :
    (7*t/125)^5 = (13573*t/332750+42287/6388800)*(2*(t+1)*(3*t+1)/625)^3 := by
  linear_combination -49/974853515625000 *
    (239328*t^5+1474803*t^4+569546*t^3+132546*t^2+16710*t+863)*ht

theorem law (h : EndForm 5 8 2 5 A B u (5*J)) (hj : J ≠ 0) (hd : R.degree < 16)
    (hr : R.coeff 15 = v*B.coeff 16) (ht : B ∣ A^3-R) : Law J u v := by
  obtain ⟨f,_,term⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide)
    (q := 5) rfl
  obtain ⟨t,h₁,h₂,h₃⟩ := shape term hd hr ht
  refine ⟨13573*t/332750+42287/6388800,by linear_combination 565943282688/166375*h₁,?_⟩
  rw [h₂,h₃,mul_pow,mul_pow (u^13*_)]
  linear_combination u^39*(f.coeff 1^15)*factor h₁

theorem Law.ne (h : Law J u v) (hj : J ≠ 0) : v ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  rintro rfl
  simp [hj,hn] at he

theorem opposite (ha : 6133248000*a^2-581546112*a+20588575 = 0) (hb : 6133248000*b^2-581546112*b+20588575 = 0)
    (h : 64*a+b = 0) : False := by
  have he : b = -64*a := by linear_combination h
  rw [he] at hb
  have hh : a = 8823675/253190144 := by linear_combination (hb-4096*ha)/2419231825920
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
  linear_combination -(64*h₁+h₂)

end FiveEight

end J2.Orbit360
