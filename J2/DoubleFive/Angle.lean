module

public import J2.DoubleFive.Assignment

/-! # Classification of the normalized leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive

variable {K : Type*} [Field K] {G B C D j : K}

structure Angle (G B C D j : K) : Prop where
  first : 5*D*G+5*B*C-2*B*G^2 = 0
  second : 20*B^2*G-50*B*D-25*C^2+20*C*G^2-3*G^4 = 0
  third : 30*B^3+65*B*C*G-8*B*G^3-225*C*D-25*D*G^2 = 0
  source : 125*j = 750*D^2+150*B*G*D-180*G*C^2-90*B^2*C+24*G^3*C
  jn : j ≠ 0

variable [CharZero K]

theorem Angle.vanish (h : Angle 0 B C D j) : B = 0 ∧ C = 0 ∧ D ≠ 0 := by
  have e : B*C = 0 := by linear_combination h.first/5
  have hb : B = 0 := by
    rcases mul_eq_zero.mp e with he | he
    · exact he
    have hh : B^3 = 0 := by linear_combination h.third/30 + 15*D*he/2
    exact eq_zero_of_pow_eq_zero hh
  subst B
  have hc : C^2 = 0 := by linear_combination -h.second/25
  have hc' := eq_zero_of_pow_eq_zero hc
  subst C
  exact ⟨rfl,rfl,fun he => h.jn (by linear_combination h.source/125 + 6*D*he)⟩

structure General (B C D : K) : Prop where
  h : 3000*B^6 + 700*B^4 - 1260*B^2 - 63 = 0
  c : 285*C + 300*B^4 - 50*B^2 - 87 = 0
  d : 5*D = B*(2-5*C)

theorem Angle.one (h : Angle 1 B C D j) :
    (B = 0 ∧ D = 0 ∧ (5*C = 1 ∨ 5*C = 3)) ∨ General B C D := by
  have hd : 5*D = B*(2-5*C) := by linear_combination h.first
  have he : 50*B^2*C-25*C^2+20*C-3 = 0 := by
    linear_combination h.second + 10*B*hd
  by_cases hb : B = 0
  · subst B
    have hh : (5*C-1)*(5*C-3) = 0 := by linear_combination -he
    left
    exact ⟨rfl,by linear_combination hd/5,by simpa only [mul_eq_zero,sub_eq_zero] using hh⟩
  have hg : 10*B^2+75*C^2-6 = 0 := by
    apply (mul_eq_zero.mp (show B*(10*B^2+75*C^2-6) = 0 by
      linear_combination h.third/3 + (45*C+5)*hd/3)).resolve_left hb
  have hl : (30*B^2+12)*C+2*B^2-3 = 0 := by
    linear_combination (3*he+hg)/5
  have hc : 285*C+300*B^4-50*B^2-87 = 0 := by
    linear_combination (30*B^2+12)*hg + (5-75*C)*hl
  right
  refine ⟨?_,hc,hd⟩
  linear_combination (10*B^2+4)*hc-95*hl

end J2.DoubleFive
