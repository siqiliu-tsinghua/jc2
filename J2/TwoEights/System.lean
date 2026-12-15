module

public import J2.TwoNinetyFour.Clock
public import J2.Eightfold.AngleLaw

/-! # Endpoint coordinates for the sextic factor of the double octuple clock -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Polynomial

open TwoTwentyEight SexticClock
open TwoNinetyFour (quartic)

variable {K : Type*} [Field K] {z a b c d e g h j : K}

def sextic (z a b c d e : K) :=
  slot 1 z (slot a b (slot c d (C e)))

def relation (M T : K[X]) :=
  13*V K*M*T+3*span K*derivative M*T-11*span K*M*derivative T-13*M

def components (z a b c d e g h j : K) :=
  slot (3*a+2*g*z+2*h+30) (3*b+2*g+2*h*z+36*z) (
  slot (5*a*h+42*a+5*b*g+6*c+14*g*z-14*h-9*j*z) (5*a*g+5*b*h+48*b+6*d-8*h*z-9*j) (
  slot (-2*a*h+26*b*g-6*b*j+8*c*h+54*c+8*d*g+9*e-30*j*z) (-6*a*j+4*b*h+8*c*g+8*d*h+60*d) (
  slot (-18*b*j+10*c*h+38*d*g-3*d*j+11*e*h+66*e) (-3*c*j+16*d*h+11*e*g) (
  C (-6*d*j+22*e*h)))))

structure Rows (z a b c d e g h j : K) : Prop where
  one : 3*a+2*g*z+2*h+30 = 0
  two : 3*b+2*g+2*h*z+36*z = 0
  three : 5*a*h+42*a+5*b*g+6*c+14*g*z-14*h-9*j*z = 0
  four : 5*a*g+5*b*h+48*b+6*d-8*h*z-9*j = 0
  five : -2*a*h+26*b*g-6*b*j+8*c*h+54*c+8*d*g+9*e-30*j*z = 0
  six : -6*a*j+4*b*h+8*c*g+8*d*h+60*d = 0
  seven : -18*b*j+10*c*h+38*d*g-3*d*j+11*e*h+66*e = 0
  eight : -3*c*j+16*d*h+11*e*g = 0
  nine : -6*d*j+22*e*h = 0

theorem Rows.flip (r : Rows z a b c d e g h j) : Rows (-z) a (-b) c (-d) e (-g) h (-j) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := r
  constructor
  · linear_combination r1
  · linear_combination -r2
  · linear_combination r3
  · linear_combination -r4
  · linear_combination r5
  · linear_combination -r6
  · linear_combination r7
  · linear_combination -r8
  · linear_combination r9

set_option maxHeartbeats 3000000 in
theorem expansion (z a b c d e g h j : K) :
    relation (sextic z a b c d e) (quartic j g h) = span K*components z a b c d e g h j := by
  simp only [relation,sextic,quartic,slot,components,derivative_one,derivative_mul,
    derivative_C,derivative_span,derivative_V,map_one,map_add,map_sub,map_neg,
    map_mul,map_ofNat,zero_mul,mul_zero,zero_add,add_zero]
  linear_combination
    ((-3*C d*C j+11*C e*C h)*span K^4+
      (-6*C b*C j+8*C c*C h+8*C d*C g+22*C e)*span K^3+
      (5*C a*C h+5*C b*C g+19*C c-9*C j*C z)*span K^2+
      (16*C a+2*C g*C z+2*C h)*span K+
      V K*(8*C d*C h*span K^3+(5*C b*C h+19*C d)*span K^2+
        (16*C b+2*C h*C z)*span K+13*C z)+13)*square_V K

theorem rows [CharZero K] (he : relation (sextic z a b c d e) (quartic j g h) = 0) :
    Rows z a b c d e g h j := by
  rw [expansion] at he
  obtain ⟨h₁,h₂,he⟩ := slot_zero ((mul_eq_zero.mp he).resolve_left span_monic.ne_zero)
  obtain ⟨h₃,h₄,he⟩ := slot_zero he
  obtain ⟨h₅,h₆,he⟩ := slot_zero he
  obtain ⟨h₇,h₈,he⟩ := slot_zero he
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,C_eq_zero.mp he⟩

end J2.TwoEights
