module

public import J2.SevenNine.Equations

/-! # Elimination of the first odd correction by the two leading equations -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {a b c d e h k j s v l m r : K} {f g w : K[X]}

variable [CharZero K]
namespace Crown
variable (p : Crown a b c d e h k j)
include p

omit [CharZero K] in
theorem cn : c ≠ 0 := by
  intro he
  apply p.jn
  rw [← p.h6,he,mul_zero,zero_mul]

omit [CharZero K] in
theorem kn : k ≠ 0 := by
  intro he
  apply p.jn
  rw [← p.h6,he,mul_zero]

theorem d_eq : d = 9*a/7 := by linear_combination -p.h0/7

theorem e_eq : e = 9*(a^2+7*b)/49 := by
  have he := p.h1
  rw [p.d_eq] at he
  linear_combination -he/14

theorem h_eq : h = -3*(5*a^3-42*a*b-147*c)/343 := by
  have he := p.h2
  rw [p.e_eq,p.d_eq] at he
  linear_combination -he/21

theorem k_eq : k = 9*(5*a^4-35*a^2*b+98*a*c+49*b^2)/2401 := by
  have he := p.h3
  rw [p.h_eq,p.e_eq,p.d_eq] at he
  linear_combination -he/28

theorem first : 19*a^5-140*a^3*b+245*a^2*c+245*a*b^2-686*b*c = 0 := by
  have he := p.h4
  rw [p.k_eq,p.h_eq,p.e_eq] at he
  linear_combination -2401*he/45

theorem second : 25*a^4*b+35*a^3*c-175*a^2*b^2+196*a*b*c+245*b^3-1029*c^2 = 0 := by
  have he := p.h5
  rw [p.k_eq,p.h_eq] at he
  linear_combination -2401*he/18

theorem an : a ≠ 0 := by
  rintro rfl
  have hb : b = 0 := (mul_eq_zero.mp (show b*c = 0 by linear_combination -p.first/686)).resolve_right p.cn
  apply pow_ne_zero 2 p.cn
  have he := p.second
  rw [hb] at he
  linear_combination -he/1029

theorem slope : 5*a^2-14*b ≠ 0 := by
  intro he
  have h₁ := p.first
  rw [show b = 5*a^2/14 by linear_combination -he/14] at h₁
  apply pow_ne_zero 5 p.an
  linear_combination 4*h₁

theorem kill (t : First a b d e s l m) : s = 0 ∧ l = 0 ∧ m = 0 := by
  have hl : l = 9*s/7 := by linear_combination -t.e0/42
  have hm : m = 18*s*a/49 := by
    have he := t.e1
    rw [hl,p.d_eq] at he
    linear_combination -he/56
  have he := t.e2
  rw [hl,hm,p.e_eq] at he
  have hs := (mul_eq_zero.mp (show s*(5*a^2-14*b) = 0 by
    linear_combination -49*he/90)).resolve_right p.slope
  exact ⟨hs,by rw [hl,hs]; ring,by rw [hm,hs]; ring⟩

end Crown

theorem Crest.parity (p : Crest f g w s j v) : s = 0 ∧ w = 0 ∧ v = 0 := by
  obtain ⟨hs,h₀,h₁⟩ := p.crown.kill p.first
  have hw : w = 0 := by
    ext i
    rw [coeff_zero]
    rcases (show i = 0 ∨ i = 1 ∨ w.natDegree < i by have := p.rp; omega) with rfl|rfl|hi
    · exact h₀
    · exact h₁
    exact coeff_eq_zero_of_natDegree_lt hi
  refine ⟨hs,hw,?_⟩
  have he := p.extra
  simp only [hs,hw,map_zero,mul_zero,zero_mul,sub_zero,add_zero] at he
  by_contra hn
  exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) p.jn) hn))
    (pow_ne_zero 4 X_ne_zero) he.symm

end J2.SevenNine
