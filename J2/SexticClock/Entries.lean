module

public import J2.SexticClock.Form

/-! # The eleven scalar coefficients of the normalized clock -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] {A B L M P Q T f₀ : K[X]}
    {x a b c d e f g h u v w r s t j z : K} {n : ℕ}
open TwoTwentyEight hiding Twin

def slot (u v : K) (L : K[X]) := C u+V K*C v+span K*L

def entries (x a b c d e f g h : K) :=
  slot (13*f+16*x+60) 0 (
  slot (15*a+12*f*x+44*f+9*g+56*x) (15*c+9*d) (
  slot (11*a*f+52*a+14*b+40*f*x+8*g*x+28*g+5*h) (11*c*f+50*c+8*d*x+5*e) (
  slot (36*a*f+7*a*g+10*b*f+48*b+7*c*d+24*g*x+4*h*x+12*h) (7*a*d+34*c*f+7*c*g+4*e*x) (
  slot (20*a*g+3*a*h+32*b*f+6*b*g+26*c*d+3*c*e+8*h*x) (3*a*e+6*b*d+18*c*g+3*c*h) (
  slot (4*a*h+16*b*g+2*b*h+10*c*e) (2*b*e+2*c*h) 0)))))

structure Equations (x a b c d e f g h : K) : Prop where
  first : 13*f+16*x+60 = 0
  second : 15*a+12*f*x+44*f+9*g+56*x = 0
  third : 11*a*f+52*a+14*b+40*f*x+8*g*x+28*g+5*h = 0
  fourth : 36*a*f+7*a*g+10*b*f+48*b+7*c*d+24*g*x+4*h*x+12*h = 0
  fifth : 20*a*g+3*a*h+32*b*f+6*b*g+26*c*d+3*c*e+8*h*x = 0
  sixth : 4*a*h+16*b*g+2*b*h+10*c*e = 0
  two : 15*c+9*d = 0
  three : 11*c*f+50*c+8*d*x+5*e = 0
  four : 7*a*d+34*c*f+7*c*g+4*e*x = 0
  five : 3*a*e+6*b*d+18*c*g+3*c*h = 0
  six : 2*b*e+2*c*h = 0

theorem slot_zero [CharZero K] (h : slot u v L = 0) : u = 0 ∧ v = 0 ∧ L = 0 := by
  have ha := congrArg (eval 0) h
  have hb := congrArg (eval 1) h
  norm_num [slot,V,span] at ha hb
  have hu : u = 0 := by linear_combination (ha+hb)/2
  have hv : v = 0 := by linear_combination (hb-ha)/2
  refine ⟨hu,hv,?_⟩
  rw [slot,hu,hv,map_zero,mul_zero,add_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left span_monic.ne_zero

theorem read_entries [CharZero K] (he : entries x a b c d e f g h = 0) :
    Equations x a b c d e f g h := by
  obtain ⟨a₁,_,h₁⟩ := slot_zero he
  obtain ⟨a₂,b₂,h₂⟩ := slot_zero h₁
  obtain ⟨a₃,b₃,h₃⟩ := slot_zero h₂
  obtain ⟨a₄,b₄,h₄⟩ := slot_zero h₃
  obtain ⟨a₅,b₅,h₅⟩ := slot_zero h₄
  obtain ⟨a₆,b₆,_⟩ := slot_zero h₅
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,b₂,b₃,b₄,b₅,b₆⟩

end J2.SexticClock
