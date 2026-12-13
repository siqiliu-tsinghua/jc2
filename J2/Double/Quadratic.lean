module

public import J2.Double.Rows

/-! # Quadratic approximate square root -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Quadratic

variable {K : Type*} [Field K] {S T L : Plane K} {d γ i j t : ℕ}
  {G : Polynomial K} {J : K}

local notation "B" => slice S 0
local notation "U" => slice T 1
local notation "V" => slice T 0
local notation "R" => (T^2-S*L)

variable (h : Small d 2 γ i j t S T L G J)
include h

theorem s1 : slice S 1 = 0 := h.next

theorem ell : slice L 0 = U^2 := by
  have he := h.r_high (n := 2) (by decide)
  rw [sq,slice_sub,slice_mul,slice_mul] at he
  norm_num [Finset.sum_range_succ] at he
  simp (disch := decide) only [h.t_high,h.l_high,h.s_top] at he
  linear_combination -he

theorem r1 : slice R 1 = 2*U*V := by
  rw [sq,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,s1 h,h.l_high (n := 1) (by decide)]
  ring

theorem r0 : slice R 0 = V^2-B*U^2 := by
  rw [sq T,slice_sub,slice_mul,slice_mul]
  norm_num [Finset.sum_range_succ,ell h]
  ring

theorem top_row :
    C J*(X^i*slice (moveY G^j) 2) = 3*eulerOp (7*d) 2 (2*U*V) := by
  have e := h.row 2
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.t_high,h.l_high,h.s_high,h.s_top,h.r_high,r1 h,map_zero,
    derivative_one,mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one] at e
  unfold eulerOp
  push_cast
  linear_combination e

theorem second_row :
    C J*(X^i*slice (moveY G^j) 1) = 6*eulerOp (4*d) 1 (V^2-B*U^2) := by
  have e := h.row 1
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.t_high,h.l_high,s1 h,h.s_top,h.r_high,r0 h,map_zero,
    mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,mul_one] at e
  unfold eulerOp
  push_cast
  linear_combination e

theorem constant_row (hz : 2*U*V = 0) :
    C J*(X^i*slice (moveY G^j) 0) = -eulerOp (9*d) 2 (U^3) := by
  have e := h.row 0
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  simp (disch := decide) only [h.l_high,s1 h,ell h,r1 h,hz] at e
  unfold eulerOp
  norm_num [derivative_pow,map_ofNat] at e ⊢
  linear_combination e

end J2.Double.Quadratic
