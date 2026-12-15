module

public import J2.SexticClock.Entries

/-! # Incompatibility of opposite endpoint values for a quartic clock -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial

variable {K : Type*} [Field K] {A B L M T F S : Polynomial K}
    {a b c d e g u v w z : K}

open TwoTwentyEight SexticClock

def components (a b c d e g : K) :=
  slot (6*b+2*e) (6*c+2*g+48) (
  slot (12*a+8*b*g+60*b+8*c*e-12*d+20*e) (8*b*e+8*c*g+72*c-8*g) (
  slot (14*a*g+84*a+4*b*g-6*c*d+44*c*e-36*d) (14*a*e-6*b*d+16*c*g) (
  slot (28*a*g-12*c*d) 0 0)))

theorem incompatible [CharZero K] (h : components a b c d e g = 0) : False := by
  obtain ⟨he,hg,h⟩ := slot_zero h
  obtain ⟨h₂,h₅,h⟩ := slot_zero h
  obtain ⟨h₃,h₆,h⟩ := slot_zero h
  obtain ⟨h₄,_,_⟩ := slot_zero h
  have ee : e = -3*b := by linear_combination he/2
  have eg : g = -3*c-24 := by linear_combination hg/2
  rw [ee,eg] at h₂ h₃ h₅ h₆
  rw [eg] at h₄
  have ea : a = -10*b := by linear_combination (h₃-h₄/2-3*h₂)/48
  rw [ea] at h₂ h₄ h₆
  have ed : d = -(4*c+26)*b := by linear_combination -h₂/12
  rw [ed] at h₄ h₆
  have hv : b*(c+10)*(c+14) = 0 := by linear_combination h₄/48
  have hp : b^2+c^2+4*c-8 = 0 := by linear_combination -h₅/24
  have hq : (c+24)*b^2-2*c^2-16*c = 0 := by linear_combination h₆/24
  rcases mul_eq_zero.mp hv with hv|hv
  · rcases mul_eq_zero.mp hv with hv|hv
    · subst b
      have hh : c = -2 := by linear_combination -(hq+2*hp)/8
      rw [hh] at hp
      norm_num at hp
    · rw [show c = -10 by linear_combination hv] at hp hq
      have : (1:K) = 0 := by linear_combination (14*hp-hq)/768
      exact one_ne_zero this
  · rw [show c = -14 by linear_combination hv] at hp hq
    have : (1:K) = 0 := by linear_combination (10*hp-hq)/1488
    exact one_ne_zero this

def quartic (a b c : K) := V K+span K*(C b+C a*span K+V K*C c)

def relation (M T : K[X]) :=
  16*V K*T*M+6*span K*T*derivative M-14*span K*M*derivative T-16*M

set_option maxHeartbeats 1800000 in
theorem expand (a b c d e g : K) :
    relation (quartic a b c) (quartic d e g) = span K*components a b c d e g := by
  simp only [relation,quartic,derivative_mul,derivative_C,derivative_span,derivative_V,
    components,slot,map_add,map_sub,map_mul,map_zero,map_ofNat,zero_mul,mul_zero,zero_add,add_zero]
  linear_combination
    ((14*C a*C g-6*C c*C d)*span K^3+(28*C a+8*C b*C g+8*C c*C e-12*C d)*span K^2+
      (22*C b+2*C e)*span K+V K*(8*C c*C g*span K^2+(22*C c+2*C g)*span K+16))*square_V K

end J2.TwoNinetyFour
