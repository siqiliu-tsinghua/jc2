module

public import J2.TwoTwenty.Highest

/-! # Centering the homogeneous solution without inverting the separation of the axes -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {r s : ℕ} {δ J : K}
  {f g F G H I U V b T : Polynomial K}

local notation "D" => GD.radial

def centered (r : ℕ) (c : K) (U V f : Polynomial K) :=
  let B := action r U V f
  25*((r:Polynomial K)*f*flow r 1 U V B-((r:Polynomial K)-1)*B^2) -
    30*((r:Polynomial K)*f)^2*(C c*X^2)

def adjust (d : K) (U T : Polynomial K) := T + X^21*(5*U*(C d*X))

theorem adjust_degree (d : K) (hu : U.natDegree ≤ 1) (ht : T.natDegree ≤ 23) :
    (adjust d U T).natDegree ≤ 23 := by
  refine (natDegree_add_le ..).trans (max_le ht ((natDegree_mul_le ..).trans ?_))
  have h₁ := natDegree_C_mul_le (5:K) U
  rw [map_ofNat] at h₁
  have h₂ := natDegree_C_mul_le d X
  rw [natDegree_X] at h₂
  rw [natDegree_X_pow]
  have : (5*U*(C d*X)).natDegree ≤ (5*U).natDegree + (C d*X).natDegree := natDegree_mul_le
  omega

theorem adjust_last [CharZero K] (hh : 2*T.coeff 23 = 5*δ*(δ-U.coeff 1)) :
    (adjust (δ/2) U T).coeff 23 = 10*(δ/2)^2 := by
  rw [adjust,coeff_add,show 23 = 21+2 by rfl,coeff_X_pow_mul,← mul_assoc,coeff_mul_X,
    mul_comm _ (C _),coeff_C_mul,coeff_ofNat_mul]
  norm_num
  linear_combination hh/2

theorem adjust_operator (r : ℕ) (d : K) (f U T : Polynomial K) :
    operator r 5 0 f (adjust d U T) = operator r 5 0 f T +
      5*X^21*(C d*X)*((r:Polynomial K)*f*(22*U+D U)-5*D f*U) := by
  unfold operator
  rw [adjust,show D (T+X^21*(5*U*(C d*X))) = D T+D (X^21*(5*U*(C d*X))) by
    rw [GD.radial,map_add,mul_add]; rfl,D_mul,D_X_pow,D_mul (5*U),D_mul 5,D_const]
  norm_num [GD.radial]
  ring

set_option maxHeartbeats 1300000 in
theorem center_formula [CharZero K]
    (hv : 6*V = D U + 26*U) (hf : F = action r U (V+C (δ/2)*X) f)
    (hs : 5*X^21*remainder r δ U (V+C (δ/2)*X) f F H = operator r 5 0 f T) :
    (r:Polynomial K)*f*operator r 5 0 f (adjust (δ/2) U T) +
      X^21*centered r ((δ/2)^2) U V f =
      25*X^21*(2*(r:Polynomial K)*f*H-((r:Polynomial K)-1)*F^2) := by
  have hd : C δ = 2*C (δ/2) := by
    rw [← map_ofNat C 2,← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  rw [adjust_operator,← hs,hf]
  simp only [remainder,centered,defect,flow,action,GD.radial,map_sub,map_add,derivative_mul,
    derivative_natCast,derivative_C,derivative_X,Nat.cast_one,map_pow] at hv ⊢
  rw [hd]
  linear_combination -5*X^21*(C (δ/2)*X)*((r:Polynomial K)*f)^2*hv

end J2.TwoTwenty
