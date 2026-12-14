module

public import J2.Seventeen.Equations
public import J2.Seventeen.Move

/-! # Spacing of the quadratic and cubic vector fields in the seventeenfold chart -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A a : K[X]} {u v w z c : K}

structure Peak (A : K[X]) : Prop where
  top : A.coeff 34 ≠ 0
  h36 : A.coeff 36 = 0
  h35 : A.coeff 35 = 0
  h33 : A.coeff 33 = 0
  h32 : A.coeff 32 = 0

theorem Peak.first (p : Peak A) (ha : a.coeff 34 = 0) (hb : a.coeff 33 = 0)
    (h : 2*a = 2*(C u+C v*X+C w*X^2)*derivative A-
      derivative (C u+C v*X+C w*X^2)*A) : u = 0 ∧ v = 0 := by
  have h₁ := congrArg (fun f : K[X] => f.coeff 33) h
  have h₂ := congrArg (fun f : K[X] => f.coeff 34) h
  simp only [map_add,derivative_mul,derivative_C,derivative_pow,derivative_X,
    zero_mul,zero_add,mul_one,add_mul,mul_add,mul_assoc,coeff_add,coeff_sub,
    coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',coeff_derivative] at h₁ h₂
  norm_num [map_ofNat,p.h35,p.h33,p.h32,ha,hb,coeff_C_mul,coeff_X_mul,coeff_ofNat_mul,
    mul_assoc] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (68:K) ≠ 0) p.top)
    linear_combination -h₁
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (67:K) ≠ 0) p.top)
  linear_combination -h₂

theorem Peak.second (p : Peak A) (ha : a.coeff 35 = 0) (hb : a.coeff 34 = 0)
    (h : 3*a = 3*(C z+C u*X+C v*X^2+C w*X^3)*derivative A-
      2*derivative (C z+C u*X+C v*X^2+C w*X^3)*A+C c) : u = 0 ∧ v = 0 := by
  have h₁ := congrArg (fun f : K[X] => f.coeff 34) h
  have h₂ := congrArg (fun f : K[X] => f.coeff 35) h
  simp only [map_add,derivative_mul,derivative_C,derivative_pow,derivative_X,
    zero_mul,zero_add,mul_one,add_mul,mul_add,mul_assoc,coeff_add,coeff_sub,
    coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',coeff_derivative] at h₁ h₂
  norm_num [map_ofNat,p.h35,p.h33,p.h32,p.h36,ha,hb,coeff_C_mul,coeff_X_mul,
    coeff_X_pow_mul',coeff_ofNat_mul,mul_assoc] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (100:K) ≠ 0) p.top)
    linear_combination -h₁
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (98:K) ≠ 0) p.top)
  linear_combination -h₂

variable {P Q R : Plane K} {H f g s : K[X]} {J : K}
    {m γ d i j k : ℕ}

namespace Site
variable (h : Site P Q f g s u J)
include h

omit [CharZero K] in
theorem peak : Peak (border (ramify 34 P)) := by
  have hd : (border (ramify 34 P)).natDegree = 34 := h.term.da
  exact ⟨(show (border (ramify 34 P)).coeff 34 = u^2 from h.term.leadA).trans_ne
    (pow_ne_zero 2 h.term.unit),coeff_eq_zero_of_natDegree_lt (by rw [hd]; decide),
    coeff_eq_zero_of_natDegree_lt (by rw [hd]; decide),
    h.term.first 33 (by decide) (by decide),h.term.first 32 (by decide) (by decide)⟩

theorem move : ∃ w c, Move (border (ramify 34 P)) (border (ramify 51 Q))
    (row 34 1 P) (row 51 1 Q) w c := by
  obtain ⟨W,c,hd,ha,hb⟩ := h.first_shape
  obtain ⟨i,j,w,rfl⟩ : ∃ i j w, W = C i+C j*X+C w*X^2 := by
    refine ⟨W.coeff 0,W.coeff 1,W.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  obtain ⟨rfl,rfl⟩ := h.peak.first (a := row 34 1 P)
    (row_gap (d := 34) h.p (by decide)) (row_gap (d := 34) h.p (by decide)) ha
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨w,c,?_,?_⟩ <;> apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  · linear_combination ha
  linear_combination hb

theorem flow (h₀ : row 34 1 P = 0) : ∃ z v c, Flow (border (ramify 34 P))
    (border (ramify 51 Q)) (row 34 2 P) (row 51 2 Q) z v c := by
  obtain ⟨W,c,hd,ha,hb⟩ := h.second_shape h₀
  obtain ⟨z,i,j,v,rfl⟩ : ∃ z i j v, W = C z+C i*X+C j*X^2+C v*X^3 := by
    refine ⟨W.coeff 0,W.coeff 1,W.coeff 2,W.coeff 3,?_⟩
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  obtain ⟨rfl,rfl⟩ := h.peak.second (a := row 34 2 P)
    (row_gap (d := 34) h.p (by decide)) (row_gap (d := 34) h.p (by decide)) ha
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨z,v,c,?_,?_⟩
  · linear_combination ha
  linear_combination hb

end Site

end J2.Seventeen
