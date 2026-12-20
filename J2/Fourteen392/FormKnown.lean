module

public import J2.Fourteen392.FormRows

/-! # 特征 29 下由附加点递推单根多项式 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open scoped Classical

variable {K : Type*} [Field K] {F G : K[X]} {z : K}

structure KnownFive (f1 f2 f3 f4 f5 a b : K) : Prop where
  val1 : f1 = 20*a
  val2 : f2 = 16*a^2+20*b
  val3 : f3 = 9*a^3+3*a*b
  val4 : f4 = 2*a^4+27*a^2*b+16*b^2
  val5 : f5 = 18*a^5+8*a^3*b+27*a*b^2
  val6 : 16*a^6+3*a^4*b+12*a^2*b^2+9*b^3 = 0

set_option maxHeartbeats 3000000 in
theorem RowsFive.solve [CharP K 29] {f1 f2 f3 f4 f5 a b : K}
    (h : RowsFive f1 f2 f3 f4 f5 a b) : KnownFive f1 f2 f3 f4 f5 a b := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  have h1 : f1 = 20*a := by
    have hr := h.eq1
    linear_combination (-10)*hr + (10*a+9*f1)*hp
  have h2 : f2 = 16*a^2+20*b := by
    have hr := h.eq2
    rw [h1] at hr
    linear_combination (-5)*hr + (96*a^2+5*b+4*f2)*hp
  have h3 : f3 = 9*a^3+3*a*b := by
    have hr := h.eq3
    rw [h1,h2] at hr
    linear_combination (-13)*hr + (179*a^3+493*a*b+9*f3)*hp
  have h4 : f4 = 2*a^4+27*a^2*b+16*b^2 := by
    have hr := h.eq4
    rw [h2,h3] at hr
    linear_combination (12)*hr + (-82*a^4-207*a^2*b-224*b^2-7*f4)*hp
  have h5 : f5 = 18*a^5+8*a^3*b+27*a*b^2 := by
    have hr := h.eq5
    rw [h3,h4] at hr
    linear_combination (-2)*hr + (2*a^5+50*a^3*b+25*a*b^2+f5)*hp
  have h6 : 16*a^6+3*a^4*b+12*a^2*b^2+9*b^3 = 0 := by
    have hr := h.eq6
    rw [h4,h5] at hr
    linear_combination (-8)*hr + (80*a^6+47*a^4*b+276*a^2*b^2+93*b^3)*hp
  exact ⟨h1,h2,h3,h4,h5,h6⟩

structure KnownSeven (f1 f2 f3 f4 f5 f6 f7 a b c d e : K) : Prop where
  val1 : f1 = 20*a
  val2 : f2 = 16*a^2+20*b
  val3 : f3 = 9*a^3+3*a*b+20*c
  val4 : f4 = 2*a^4+27*a^2*b+3*a*c+16*b^2+20*d
  val5 : f5 = 18*a^5+8*a^3*b+27*a^2*c+27*a*b^2+3*a*d+3*b*c+20*e
  val6 : f6 = 16*a^6+3*a^4*b+8*a^3*c+12*a^2*b^2+27*a^2*d+25*a*b*c+3*a*e+9*b^3+3*b*d+16*c^2
  val7 : f7 = 3*a^7+9*a^5*b+3*a^4*c+6*a^3*b^2+8*a^3*d+24*a^2*b*c+27*a^2*e+8*a*b^3+25*a*b*d+27*a*c^2+27*b^2*c+3*b*e+3*c*d
  val8 : 23*a^8+21*a^6*b+9*a^5*c+8*a^4*b^2+3*a^4*d+12*a^3*b*c+8*a^3*e+6*a^2*b^3+24*a^2*b*d+12*a^2*c^2+24*a*b^2*c+25*a*b*e+25*a*c*d+2*b^4+27*b^2*d+27*b*c^2+3*c*e+16*d^2 = 0
  val9 : 11*a^7*b+9*a^6*c+4*a^5*b^2+5*a^5*d+2*a^4*e+22*a^3*b^3+9*a^3*b*d+19*a^3*c^2+15*a^2*b^2*c+10*a^2*b*e+10*a^2*c*d+10*a*b^4+17*a*b^2*d+17*a*b*c^2+21*a*c*e+25*a*d^2+8*b^3*c+27*b^2*e+25*b*c*d+9*c^3+3*d*e = 0
  val10 : 13*a^7*c+14*a^6*d+10*a^5*b*c+26*a^5*e+28*a^4*b*d+13*a^4*c^2+26*a^3*b^2*c+18*a^3*b*e+3*a^3*c*d+25*a^2*b^2*d+17*a^2*b*c^2+11*a^2*c*e+20*a^2*d^2+25*a*b^3*c+10*a*b^2*e+13*a*b*c*d+a*c^3+13*a*d*e+26*b^3*d+b^2*c^2+27*b*c*e+28*b*d^2+27*c^2*d+16*e^2 = 0
  val11 : 12*a^7*d+26*a^6*e+7*a^5*b*d+23*a^4*b*e+12*a^4*c*d+24*a^3*b^2*d+13*a^3*c*e+3*a^3*d^2+5*a^2*b^2*e+9*a^2*b*c*d+25*a^2*d*e+3*a*b^3*d+8*a*b*c*e+13*a*b*d^2+21*a*c^2*d+23*a*e^2+11*b^3*e+21*b^2*c*d+6*b*d*e+26*c^2*e+12*c*d^2 = 0

set_option maxHeartbeats 3000000 in
theorem RowsSeven.solve [CharP K 29] {f1 f2 f3 f4 f5 f6 f7 a b c d e : K}
    (h : RowsSeven f1 f2 f3 f4 f5 f6 f7 a b c d e) : KnownSeven f1 f2 f3 f4 f5 f6 f7 a b c d e := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  have h1 : f1 = 20*a := by
    have hr := h.eq1
    linear_combination (-10)*hr + (10*a+9*f1)*hp
  have h2 : f2 = 16*a^2+20*b := by
    have hr := h.eq2
    rw [h1] at hr
    linear_combination (-5)*hr + (96*a^2+5*b+4*f2)*hp
  have h3 : f3 = 9*a^3+3*a*b+20*c := by
    have hr := h.eq3
    rw [h1,h2] at hr
    linear_combination (-13)*hr + (179*a^3+493*a*b+15*c+9*f3)*hp
  have h4 : f4 = 2*a^4+27*a^2*b+3*a*c+16*b^2+20*d := by
    have hr := h.eq4
    rw [h1,h2,h3] at hr
    linear_combination (12)*hr + (-82*a^4-207*a^2*b-447*a*c-224*b^2-16*d-7*f4)*hp
  have h5 : f5 = 18*a^5+8*a^3*b+27*a^2*c+27*a*b^2+3*a*d+3*b*c+20*e := by
    have hr := h.eq5
    rw [h1,h2,h3,h4] at hr
    linear_combination (-2)*hr + (2*a^5+50*a^3*b+35*a^2*c+25*a*b^2+73*a*d+73*b*c+2*e+f5)*hp
  have h6 : f6 = 16*a^6+3*a^4*b+8*a^3*c+12*a^2*b^2+27*a^2*d+25*a*b*c+3*a*e+9*b^3+3*b*d+16*c^2 := by
    have hr := h.eq6
    rw [h1,h2,h3,h4,h5] at hr
    linear_combination (8)*hr + (-80*a^6-47*a^4*b-184*a^3*c-276*a^2*b^2-151*a^2*d-53*a*b*c-287*a*e-93*b^3-287*b*d-144*c^2-3*f6)*hp
  have h7 : f7 = 3*a^7+9*a^5*b+3*a^4*c+6*a^3*b^2+8*a^3*d+24*a^2*b*c+27*a^2*e+8*a*b^3+25*a*b*d+27*a*c^2+27*b^2*c+3*b*e+3*c*d := by
    have hr := h.eq7
    rw [h2,h3,h4,h5,h6] at hr
    linear_combination (11)*hr + (-79*a^7-138*a^5*b-57*a^4*c-114*a^3*b^2-229*a^3*d-544*a^2*b*c-216*a^2*e-229*a*b^3-68*a*b*d-106*a*c^2-161*b^2*c-387*b*e-387*c*d-3*f7)*hp
  have h8 : 23*a^8+21*a^6*b+9*a^5*c+8*a^4*b^2+3*a^4*d+12*a^3*b*c+8*a^3*e+6*a^2*b^3+24*a^2*b*d+12*a^2*c^2+24*a*b^2*c+25*a*b*e+25*a*c*d+2*b^4+27*b^2*d+27*b*c^2+3*c*e+16*d^2 = 0 := by
    have hr := h.eq8
    rw [h3,h4,h5,h6,h7] at hr
    linear_combination (-6)*hr + (7*a^8+69*a^6*b+81*a^5*c+22*a^4*b^2+27*a^4*d+108*a^3*b*c+112*a^3*e+54*a^2*b^3+276*a^2*b*d+168*a^2*c^2+246*a*b^2*c+35*a*b*e+35*a*c*d+28*b^4+93*b^2*d+63*b*c^2+207*c*e+104*d^2)*hp
  have h9 : 11*a^7*b+9*a^6*c+4*a^5*b^2+5*a^5*d+2*a^4*e+22*a^3*b^3+9*a^3*b*d+19*a^3*c^2+15*a^2*b^2*c+10*a^2*b*e+10*a^2*c*d+10*a*b^4+17*a*b^2*d+17*a*b*c^2+21*a*c*e+25*a*d^2+8*b^3*c+27*b^2*e+25*b*c*d+9*c^3+3*d*e = 0 := by
    have hr := h.eq9
    rw [h4,h5,h6,h7] at hr
    linear_combination (14)*hr + (-17*a^7*b-131*a^6*c-52*a^5*b^2-191*a^5*d-42*a^4*b*c-26*a^4*e-34*a^3*b^3-131*a^3*b*d-65*a^3*c^2-237*a^2*b^2*c-508*a^2*b*e-508*a^2*c*d-46*a*b^4-431*a*b^2*d-361*a*b*c^2-63*a*c*e-31*a*d^2-230*b^3*c-225*b^2*e-73*b*c*d-131*c^3-473*d*e)*hp
  have h10 : 13*a^7*c+14*a^6*d+10*a^5*b*c+26*a^5*e+28*a^4*b*d+13*a^4*c^2+26*a^3*b^2*c+18*a^3*b*e+3*a^3*c*d+25*a^2*b^2*d+17*a^2*b*c^2+11*a^2*c*e+20*a^2*d^2+25*a*b^3*c+10*a*b^2*e+13*a*b*c*d+a*c^3+13*a*d*e+26*b^3*d+b^2*c^2+27*b*c*e+28*b*d^2+27*c^2*d+16*e^2 = 0 := by
    have hr := h.eq10
    rw [h5,h6,h7] at hr
    linear_combination (1)*hr + (-a^7*c-10*a^6*d-4*a^5*b*c-14*a^5*e-a^4*b*d-a^4*c^2-2*a^3*b^2*c-6*a^3*b*e-9*a^3*c*d-7*a^2*b^2*d-11*a^2*b*c^2-35*a^2*c*e-17*a^2*d^2-3*a*b^3*c-22*a*b^2*e-28*a*b*c*d-13*a*c^3-4*a*d*e-5*b^3*d-13*b^2*c^2-3*b*c*e-b*d^2-11*c^2*d-16*e^2)*hp
  have h11 : 12*a^7*d+26*a^6*e+7*a^5*b*d+23*a^4*b*e+12*a^4*c*d+24*a^3*b^2*d+13*a^3*c*e+3*a^3*d^2+5*a^2*b^2*e+9*a^2*b*c*d+25*a^2*d*e+3*a*b^3*d+8*a*b*c*e+13*a*b*d^2+21*a*c^2*d+23*a*e^2+11*b^3*e+21*b^2*c*d+6*b*d*e+26*c^2*e+12*c*d^2 = 0 := by
    have hr := h.eq11
    rw [h6,h7] at hr
    linear_combination (-7)*hr + (12*a^7*d+82*a^6*e+35*a^5*b*d+16*a^4*b*e+12*a^4*c*d+24*a^3*b^2*d+41*a^3*c*e+31*a^3*d^2+61*a^2*b^2*e+93*a^2*b*c*d+242*a^2*d*e+31*a*b^3*d+127*a*b*c*e+97*a*b*d^2+105*a*c^2*d+16*a*e^2+46*b^3*e+105*b^2*c*d+27*b*d*e+82*c^2*e+12*c*d^2)*hp
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩


end J2.Fourteen392
