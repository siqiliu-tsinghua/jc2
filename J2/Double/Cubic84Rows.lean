module

public import J2.Double.CubicFactor
public import J2.Univariate.Valuation

/-! # Euler equations on the compressed (56,84) table -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] [CharZero K] {S T L : Plane K}
  {J : K} {G E : Polynomial K}

theorem recover30 (he : C J*X^30 = -3*eulerOp 91 3 E) :
    C J*X^30 = -3*E := by
  have h₁ : eulerOp 91 3 E = C (-3:K)⁻¹*(C J*X^30) :=
    euler_scaled (by norm_num) (by rw [map_neg,map_ofNat]; exact he.symm)
  have hh (n : ℕ) (hn : n ≠ 30) : E.coeff n = 0 :=
    euler_coeff_eq_zero h₁ (by rw [coeff_C_mul,coeff_C_mul_X_pow,ite_eq_right hn,mul_zero])
      (by omega)
  have h₂ : eulerOp 91 3 E = E := by
    ext i
    rw [coeff_eulerOp]
    by_cases hi : i = 30
    · subst i; norm_num
    · rw [hh _ hi,mul_zero]
  rwa [h₂] at he

local notation "A" => slice S 1
local notation "B" => slice S 0
local notation "U" => slice T 2
local notation "V" => slice T 1
local notation "W" => slice T 0
local notation "R" => (T^2-S*L)

def dRow (d : ℤ) (p : Polynomial K) := (d:Polynomial K)*p-X*derivative p

theorem constant84 (h : Small 7 3 4 30 1 2 S T L G J)
    (h₁ : slice R 1 = 0) :
    -(C J*X^30)*G =
      3*(dRow 14 W*U^2 - V*dRow 21 (2*U*V) + A*dRow 28 (rem0 B U V W)) := by
  have e := h.row 0
  rw [pow_one,moveY,slice_sub,slice_along,ite_eq_left rfl,
    show slice (y K) 0 = 0 by simpa using slice_y_pow (K := K) 1 0] at e
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at e
  rw [h₁,ell0 h,ell1 h,r0 h] at e
  unfold dRow
  norm_num at e ⊢
  linear_combination e

theorem compare84 (h : Small 7 3 4 30 1 2 S T L G J) :
    rem2 A U V W = 0 ∧ rem1 A B U V W = 0 ∧
    eulerOp 28 1 (U^3-3*rem0 B U V W) = 0 ∧ C J*X^30 = -3*(U^2*V) ∧
    -(C J*X^30)*G =
      3*(dRow 14 W*U^2 - V*dRow 21 (2*U*V) + A*dRow 28 (rem0 B U V W)) := by
  have hh := (bound_moveY G).pow 1
  have h₄ := fourth h
  have h₃ := third h
  rw [hh.slice_zero (by decide),mul_zero,mul_zero] at h₄ h₃
  have h₂ := euler_zero ((mul_eq_zero.mp h₄.symm).resolve_left (by norm_num)) (by decide)
  have h₁ := euler_zero ((mul_eq_zero.mp h₃.symm).resolve_left (by norm_num)) (by decide)
  refine ⟨(r2 h).symm.trans h₂,(r1 h).symm.trans h₁,?_,?_,constant84 h h₁⟩
  · have he := second h h₂ h₁
    rw [hh.slice_zero (by decide),mul_zero,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  · have he := first h h₂ h₁
    rw [slice_moveY_pow,mul_one] at he
    exact recover30 he

end J2.Double.Cubic
