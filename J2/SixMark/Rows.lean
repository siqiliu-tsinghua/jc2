module

public import J2.SixMark.Eliminate
public import J2.Fourteen.Setup

/-! # Eliminating the projective coordinates of the residual moments -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Fourteen

variable {L : Type*} [Field L] {σ : ℕ → L} {a b c d l x y z : L}
variable [CharP L 5]
variable {t : L}

open Check

def numerator : Check.Sum :=
  scaleSum 2 (minus (add (times (2,2) i₄) (times (3,1) i₃)) (times (5,1) i₁))

local notation "ev" => Check.eval σ
local notation "u" => value σ 2
local notation "v" => value σ 3
local notation "k" => value σ 5

set_option maxHeartbeats 3000000 in
theorem linear_eval :
    ev linear = u*ev numerator-2*v*ev i₄+k*ev i₂ := by
  have hh := eval_modZero (σ:=σ) (p:=5)
    (q:=minus linear (add (minus (times (2,1) numerator) (times (3,2) i₄)) (times (5,1) i₂)))
    (by decide +kernel)
  rw [eval_minus,Check.eval_add,eval_minus,eval_times,eval_times,eval_times,
    Int.cast_one,Int.cast_ofNat,one_mul,one_mul,sub_eq_zero] at hh
  exact hh

set_option maxHeartbeats 3000000 in
theorem square_eval :
    ev square = ev i₃*ev numerator+(ev i₄)^2 := by
  have hh := eval_modZero (σ:=σ) (p:=5)
    (q:=minus square (add (mul i₃ numerator) (mul i₄ i₄))) (by decide +kernel)
  rw [eval_minus,Check.eval_add,Check.eval_mul,Check.eval_mul,← sq,sub_eq_zero] at hh
  exact hh

/-- The four rows in the residue field, before eliminating the projective coordinates. -/
structure Rows (σ : ℕ → L) (x y z t : L) : Prop where
  active : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0
  square : x*z = y^2
  one : 3*z-2*value σ 2*y+value σ 3*x+Check.eval σ i₁*t = 0
  zero : value σ 2*z-2*value σ 3*y+Check.eval σ i₂*t = 0
  minus : value σ 5*x+Check.eval σ i₃*t = 0
  last : value σ 5*y-Check.eval σ i₄*t = 0

theorem Rows.finish (h : Rows σ x y z t) (hk : k ≠ 0) (hr : Zeroes σ rest) : False := by
  have hn : k*z-ev numerator*t = 0 := by
    rw [numerator,eval_scaleSum,eval_minus,Check.eval_add,eval_times,eval_times,eval_times,
      Int.cast_one,Int.cast_ofNat,one_mul,one_mul]
    linear_combination 2*k*h.one+4*u*h.last-2*v*h.minus-k*z*five L
  have ht : t ≠ 0 := by
    intro he
    have hx := h.minus
    have hy := h.last
    rw [he,mul_zero,add_zero] at hx
    rw [he,mul_zero,sub_zero] at hy hn
    rcases h.active with h'|h'|h'|h'
    · exact mul_ne_zero hk h' hx
    · exact mul_ne_zero hk h' hy
    · exact mul_ne_zero hk h' hn
    exact h' he
  apply impossible hr hk
  · rw [linear_eval]
    apply (mul_eq_zero.mp (show (u*ev numerator-2*v*ev i₄+k*ev i₂)*t = 0 from ?_)).resolve_right ht
    linear_combination k*h.zero-u*hn+2*v*h.last
  rw [square_eval]
  apply (mul_eq_zero.mp (show (ev i₃*ev numerator+(ev i₄)^2)*t^2 = 0 from ?_)).resolve_right
    (pow_ne_zero 2 ht)
  linear_combination ev numerator*t*h.minus+k*x*hn-k^2*h.square-(k*y+ev i₄*t)*h.last

end J2.SixMark
