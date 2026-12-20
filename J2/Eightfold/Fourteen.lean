module

public import J2.Eightfold.Many

/-! # The constant term of the scaled sextic bracket -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K] {F : Family K} {S T L : Plane K} {G t : K[X]} {J : K}

local notation "A" => slice S 1
local notation "B" => slice S 0
local notation "U" => slice T 2
local notation "V" => slice T 1
local notation "W" => slice T 0
local notation "R" => (T^2-S*L)

private theorem constant_row (h : Base S T L) (d : ℕ)
    (h₂ : slice R 2 = 0) (h₁ : slice R 1 = 0) :
    3*slice (reduced d S T L) 0 =
      3*eulerOp (14*d) 3 (U*(U*W-V^2)) + A*slice (reduced d S T L) 2 := by
  have he := Base.row d 0 S T L
  have hr := h₂
  rw [h.r2,rem2] at hr
  norm_num [slice_bracket,Finset.sum_range_succ,map_ofNat] at he
  rw [h.ell1,h.ell0,h₁,h.r0] at he
  rw [h.second d h₂ h₁]
  unfold eulerOp
  norm_num [derivative_pow,derivative_mul,map_ofNat] at he ⊢
  linear_combination 3*he - 3*(4*(d:K[X])*U-3*X*derivative U)*hr

variable [CharZero K]

theorem fourteen (h : Small S T L F J G) (hv : V = U*t)
    (hw : 2*W = U*(A-t^2)) :
    ode F 14 (U^3*(A-3*t^2)) = -2*C J*F.poly^22*G := by
  obtain ⟨h₂,h₁,_⟩ := h.compare
  rw [← h.toBase.r2] at h₂
  rw [← h.toBase.r1] at h₁
  have h₀ := h.row 0
  have h₃ := h.row 2
  rw [moveY,slice_sub,← pow_one (y K),slice_y_pow,slice_along] at h₀
  rw [(bound_moveY _).slice_zero (by decide)] at h₃
  norm_num at h₀ h₃
  have hc : ode F 14 (U*(U*W-V^2)) = -C J*F.poly^22*G := by
    rw [← combine]
    apply mul_left_cancel₀ (show (3:K[X]) ≠ 0 by norm_num)
    have h₄ := constant_row h.toBase 1 h₂ h₁
    have h₅ := constant_row h.toBase 0 h₂ h₁
    norm_num at h₄ h₅
    linear_combination -3*h₀ - M F*h₄ + N F*h₅ + A*h₃
  have he : U^3*(A-3*t^2) = 2*(U*(U*W-V^2)) := by
    rw [hv]
    linear_combination -U^2*hw
  rw [he]
  unfold ode at hc ⊢
  norm_num [derivative_mul] at hc ⊢
  linear_combination 2*hc

theorem resonant_degree {p : K[X]} {m : ℤ}
    (hp : p ≠ 0) (he : (ode F m p).natDegree < F.poly.natDegree+p.natDegree) :
    m*(1+5*(F.poly.natDegree:ℤ)) = 3*p.natDegree := by
  have hd : ode F m p = eulerOp m (-5*m) F.poly*p+F.poly*eulerOp 0 3 p := by
    simp only [ode,M,D,eulerOp,Int.cast_zero,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    ring
  have hh := coeff_eq_zero_of_natDegree_lt he
  rw [hd,coeff_add,coeff_mul_add_eq_of_natDegree_le (euler_le _ _ _) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_le _ _ _),coeff_eulerOp,coeff_eulerOp] at hh
  have hn : F.poly.coeff F.poly.natDegree * p.coeff p.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr F.ne) (leadingCoeff_ne_zero.mpr hp)
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → K))
  apply mul_right_cancel₀ hn
  push_cast at hh ⊢
  linear_combination hh

theorem shift_degree_of_slice {n : ℕ} {P H : Plane K} {c : K} (h : Base S T L)
    (hd : (slice (revX 6 P) 5).natDegree ≤ n+13)
    (hf : F.poly.natDegree = 25) (hu : Scaled (revX 6 P) H 2 F)
    (hx : Light.plus G (S^2+MvPolynomial.C (2:K)*T) =
      H+MvPolynomial.C c*along (s F)^2) : G.natDegree ≤ n := by
  have h₅ : slice H 5 = 6*G := by
    have h₅ := congrArg (fun b => slice b 5) hx
    rw [map_add,map_pow,map_mul,show Light.plus G (MvPolynomial.C (2:K)) =
      MvPolynomial.C 2 from subst_C _ _ _,Light.s_poly h,Light.t_poly h,
      slice_add,slice_add,slice_scale,slice_scale,← map_pow (along (K := K))] at h₅
    rw [sq (y K^3+_+_+_),slice_mul] at h₅
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,slice_add,slice_along_term,
      slice_along,slice_y_pow] at h₅
    norm_num at h₅
    linear_combination -h₅
  have he : r F^5*slice H 5 = s F^2*slice (revX 6 P) 5 := by
    rw [← slice_scaleY,hu.eqn,← map_pow,slice_along_mul]
  rw [h₅] at he
  by_cases hg : G = 0
  · simp [hg]
  have h₁ : (r F).natDegree = 53 := by
    rw [r,natDegree_mul (by simp) (pow_ne_zero _ F.ne),natDegree_X_pow,natDegree_pow,hf]
  have h₂ : (s F).natDegree = 126 := by
    rw [s,natDegree_mul X_ne_zero (pow_ne_zero _ F.ne),natDegree_X,natDegree_pow,hf]
  have hv := natDegree_mul_le (p := s F^2) (q := slice (revX 6 P) 5)
  rw [← he,natDegree_mul (pow_ne_zero _ (rn F)) (mul_ne_zero (by norm_num) hg),
    natDegree_pow,h₁,natDegree_mul (by norm_num) hg,natDegree_ofNat,natDegree_pow,h₂] at hv
  omega

theorem shift_degree {P H : Plane K} {c : K} (h : Base S T L)
    (hp : Bound (axis 0) P 6) (hb : Bound (dir 1 4) P 264)
    (hf : F.poly.natDegree = 25) (hu : Scaled (revX 6 P) H 2 F)
    (hx : Light.plus G (S^2+MvPolynomial.C (2:K)*T) =
      H+MvPolynomial.C c*along (s F)^2) : G.natDegree ≤ 52 := by
  have hd : (slice (revX 6 P) 5).natDegree ≤ 65 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [slice_coeff,revX_entry (n := 6) hp (by decide)]
    by_contra he
    have hh := hb _ (MvPolynomial.mem_support_iff.mpr he)
    norm_num [wt_idx] at hh
    omega
  exact shift_degree_of_slice h hd hf hu hx

end J2.Eightfold
