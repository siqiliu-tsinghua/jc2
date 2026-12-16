module

public import J2.TwentyThree.Column
public import J2.GD.CubicVariation

/-! # The quadratic vector field in the first angular variation -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Residue GD
open Seventeen (ramify row_le row_entry row_gap weight_y ramify_y Move Moments)

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}

namespace Site
variable (h : Site P Q f g s u J)
include h

theorem bracket : 2*border (ramify 46 P)*derivative (border (ramify 69 Q)) -
    3*derivative (border (ramify 46 P))*border (ramify 69 Q) = C (3*J) := by
  simpa only [Nat.cast_ofNat] using h.term.eqn

theorem source : localJac 2 3 (ramify 46 P) (ramify 69 Q) =
    x K^0*vertical (C (3*J)) := by
  have ht := inward_source h.p h.q h.equation
  norm_num [ramify] at ht ⊢
  exact ht

theorem first :
    let A := border (ramify 46 P)
    let B := border (ramify 69 Q)
    let a := Seventeen.row 46 1 P
    let b := Seventeen.row 69 1 Q
    a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0 := by
  have hx := congrArg (fun U => coeffX U 1) h.source
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [Seventeen.row] at hx ⊢
  linear_combination hx

variable [CharZero K]

theorem first_shape :
    let A := border (ramify 46 P)
    let B := border (ramify 69 Q)
    ∃ (W : K[X]) (c : K), W.natDegree ≤ 2 ∧
      2*Seventeen.row 46 1 P = 2*W*derivative A-derivative W*A ∧
      4*Seventeen.row 69 1 Q = 4*W*derivative B-3*derivative W*B-2*C c*A := by
  have he := consecutive_variation (m := 2)
    (A := border (ramify 46 P)) (B := border (ramify 69 Q))
    (a := Seventeen.row 46 1 P) (b := Seventeen.row 69 1 Q) (L := 3*J)
    (by rw [h.term.da]; decide) (by norm_num only; exact h.bracket)
    (mul_ne_zero (by norm_num) h.jn) (by norm_num only [one_mul]; exact h.first)
    (by rw [h.term.da]; exact row_le (d := 46) h.p 1)
  norm_num only at he
  exact he

end Site

variable [CharZero K] {A a : K[X]} {v w : K}

structure Peak (A : K[X]) : Prop where
  top : A.coeff 46 ≠ 0
  h48 : A.coeff 48 = 0
  h47 : A.coeff 47 = 0
  h45 : A.coeff 45 = 0
  h44 : A.coeff 44 = 0

theorem Peak.first (p : Peak A) (ha : a.coeff 46 = 0) (hb : a.coeff 45 = 0)
    (h : 2*a = 2*(C u+C v*X+C w*X^2)*derivative A-
      derivative (C u+C v*X+C w*X^2)*A) : u = 0 ∧ v = 0 := by
  have h₁ := congrArg (fun f : K[X] => f.coeff 45) h
  have h₂ := congrArg (fun f : K[X] => f.coeff 46) h
  simp only [map_add,derivative_mul,derivative_C,derivative_pow,derivative_X,
    zero_mul,zero_add,mul_one,add_mul,mul_add,mul_assoc,coeff_add,coeff_sub,
    coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',coeff_derivative] at h₁ h₂
  norm_num [map_ofNat,p.h47,p.h45,p.h44,ha,hb,coeff_C_mul,coeff_X_mul,coeff_ofNat_mul,
    mul_assoc] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (92:K) ≠ 0) p.top)
    linear_combination -h₁
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (91:K) ≠ 0) p.top)
  linear_combination -h₂

namespace Site
variable (h : Site P Q f g s u J)
include h

omit [CharZero K] in
theorem peak : Peak (border (ramify 46 P)) := by
  have hd : (border (ramify 46 P)).natDegree = 46 := h.term.da
  exact ⟨(show (border (ramify 46 P)).coeff 46 = u^2 from h.term.leadA).trans_ne
    (pow_ne_zero 2 h.term.unit),coeff_eq_zero_of_natDegree_lt (by rw [hd]; decide),
    coeff_eq_zero_of_natDegree_lt (by rw [hd]; decide),
    h.term.first 45 (by decide) (by decide),h.term.first 44 (by decide) (by decide)⟩

theorem move : ∃ w c, Move (border (ramify 46 P)) (border (ramify 69 Q))
    (Seventeen.row 46 1 P) (Seventeen.row 69 1 Q) w c := by
  obtain ⟨W,c,hd,ha,hb⟩ := h.first_shape
  obtain ⟨i,j,w,rfl⟩ : ∃ i j w, W = C i+C j*X+C w*X^2 := by
    refine ⟨W.coeff 0,W.coeff 1,W.coeff 2,?_⟩
    simpa [Finset.sum_range_succ] using W.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  obtain ⟨rfl,rfl⟩ := h.peak.first (a := Seventeen.row 46 1 P)
    (row_gap (d := 46) h.p (by decide)) (row_gap (d := 46) h.p (by decide)) ha
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ha hb
  refine ⟨w,c,?_,?_⟩ <;> apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  · linear_combination ha
  linear_combination hb

end Site

end J2.TwentyThree
