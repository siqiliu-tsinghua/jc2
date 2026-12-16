module

public import J2.Quartic.System

/-! # Substitution at the critical line 2 A y + D = 0

All identities are cleared of denominators. The constant and quadratic
terms around that line exclude a discriminant of degree greater than eight.
-/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B D H F I G L : Polynomial K} {J : K}

def disc (A D F : Polynomial K) := 4*A*F-D^2

def rate (A M : Polynomial K) := A*derivative M-derivative A*M

def tangent (A B D H I : Polynomial K) := 4*A^2*I-4*A*D*H+3*D^2*B

theorem rate_eq (A D F : Polynomial K) :
    rate A (disc A D F) = 4*A^2*derivative F-2*A*D*derivative D+derivative A*D^2 := by
  norm_num [rate,disc,derivative_mul,derivative_pow,map_ofNat]
  ring

namespace System

variable (h : System A B D H F I G L J)
include h

set_option maxHeartbeats 600000 in
theorem product :
    rate A (disc A D F)*tangent A B D H I = -C J*(D^2-4*A^2*L)^2 := by
  rw [rate_eq,tangent]
  linear_combination -D^4*h.top+2*A*D^3*h.first-4*A^2*D^2*h.second+
    8*A^3*D*h.third-16*A^4*h.last

set_option maxHeartbeats 600000 in
theorem quadratic :
    3*B*rate A (disc A D F) = 2*A*derivative (tangent A B D H I) -
      5*derivative A*tangent A B D H I - C J*(6*D^2-8*A^2*L) := by
  rw [rate_eq,tangent]
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  linear_combination -4*A^2*h.second+6*A*D*h.first-6*D^2*h.top

variable [CharZero K]

theorem disc_bound : (disc A D F).natDegree ≤ 8 := by
  let R := rate A (disc A D F)
  let Z := tangent A B D H I
  have ha := h.a
  have hb := h.b
  have hd := h.d
  have hl := h.l
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hk : L ≠ 0 := ne_zero_of_natDegree_gt (show 0 < L.natDegree by omega)
  have hc : (4*A^2*L).natDegree = 17 := by
    rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero (pow_ne_zero _ hn) hk),
      natDegree_mul (pow_ne_zero _ hn) hk,natDegree_pow,ha,hl]
    norm_num
  have hw : (D^2-4*A^2*L).natDegree = 17 :=
    (natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_pow]; omega)).trans hc
  have hnw := ne_zero_of_natDegree_gt (show 0 < (D^2-4*A^2*L).natDegree by omega)
  have hnz : R*Z ≠ 0 := h.product.symm ▸
    mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr h.j)) (pow_ne_zero _ hnw)
  have hp : R.natDegree + Z.natDegree = 34 := by
    rw [← natDegree_mul (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz),
      show R*Z = _ from h.product,neg_mul,natDegree_neg,natDegree_C_mul h.j,natDegree_pow,hw]
  by_contra! ht
  have hr : 16 ≤ R.natDegree := by
    by_contra! hh
    have hv := leading 1 1 (show 0 < A.natDegree by omega) (show 0 < (disc A D F).natDegree by omega)
      (F := -R) (by simp [R,rate,mul_comm]) (by rw [natDegree_neg]; omega)
    omega
  have hz : (3*B*R).natDegree ≤ 26 := by
    rw [show 3*B*R = _ from h.quadratic]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [mul_assoc]
      refine natDegree_mul_le.trans ?_
      have := natDegree_mul_le (p := A) (q := derivative Z)
      rw [natDegree_derivative] at this
      norm_num
      change (A * derivative Z).natDegree ≤ _
      omega
    · rw [mul_assoc]
      refine natDegree_mul_le.trans ?_
      have := natDegree_mul_le (p := derivative A) (q := Z)
      rw [natDegree_derivative] at this
      norm_num
      change (derivative A * Z).natDegree ≤ _
      omega
    · rw [natDegree_C_mul h.j]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
      · norm_num [natDegree_pow]; omega
      · rw [mul_assoc]
        refine natDegree_mul_le.trans ?_
        have := natDegree_mul_le (p := A^2) (q := L)
        rw [natDegree_pow] at this
        norm_num
        omega
  rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero
    (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)) (left_ne_zero_of_mul hnz)),
    natDegree_mul (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega))
      (left_ne_zero_of_mul hnz)] at hz
  omega

end System
/-- The two lowest source rows can be replaced by an independent bound
at the critical line, for example one obtained along two light arcs. -/
structure Upper (A B D H F I L : Polynomial K) (J : K) : Prop
    extends FirstRows A B D H F I L J where
  disc_bound : (disc A D F).natDegree ≤ 8

theorem System.upper [CharZero K] (h : System A B D H F I G L J) :
    Upper A B D H F I L J := ⟨h.toFirstRows,h.disc_bound⟩

end J2.Quartic
