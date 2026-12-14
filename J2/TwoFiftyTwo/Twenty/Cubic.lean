module

public import J2.TwoFiftyTwo.Twenty.Normalize

/-! # Six coefficient equations for the compressed mother clock -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial

variable {K : Type*} [Field K] {B c θ : K} {L M R S T : Polynomial K}

structure Equations (a b c d e f : K) : Prop where
  first : 16*a + 13*d + 15 = 0
  second : 12*a*d + 14*a + 15*b + 11*d + 9*e = 0
  third : 10*a*d + 8*a*e + 11*b*d + 13*b + 14*c + 7*e + 5*f = 0
  fourth : 6*a*e + 4*a*f + 9*b*d + 7*b*e + 10*c*d + 12*c + 3*f = 0
  fifth : 2*a*f + 5*b*e + 3*b*f + 8*c*d + 6*c*e = 0
  sixth : b*f + 4*c*e + 2*c*f = 0

theorem pair_coeff (A D : Polynomial K) (i : ℕ) :
    (A*D).coeff i = ∑ j ∈ Finset.range (i+1), A.coeff j*D.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => A.coeff j*D.coeff k)]

theorem coefficient (h : cubicOp M T = 17) (i : ℕ) :
    17*(M*T).coeff (i+1)+15*(M*T).coeff i -
      ((GD.radial M*T).coeff (i+1)+(GD.radial M*T).coeff i) -
      4*((M*GD.radial T).coeff (i+1)+(M*GD.radial T).coeff i) = 0 := by
  have he : 17*(M*T)+15*(X*(M*T))-
      (GD.radial M*T+X*(GD.radial M*T))-4*(M*GD.radial T+X*(M*GD.radial T)) = 17 := by
    conv_rhs => rw [← h]
    unfold GD.radial cubicOp
    ring
  have ht := congrArg (fun p : Polynomial K => p.coeff (i+1)) he
  have hv : (17 : Polynomial K).coeff (i+1) = 0 := by
    rw [← map_ofNat (C : K →+* Polynomial K) 17,coeff_C,ite_eq_right (Nat.succ_ne_zero i)]
  simpa only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_X_mul,hv] using ht

set_option maxHeartbeats 800000 in
theorem equations (hm : M.natDegree ≤ 3) (ht : T.natDegree ≤ 3)
    (hm' : M.coeff 0 = 1) (ht' : T.coeff 0 = 1) (he : cubicOp M T = 17) :
    Equations (M.coeff 1) (M.coeff 2) (M.coeff 3) (T.coeff 1) (T.coeff 2) (T.coeff 3) := by
  have h₁ := coefficient he 0
  have h₂ := coefficient he 1
  have h₃ := coefficient he 2
  have h₄ := coefficient he 3
  have h₅ := coefficient he 4
  have h₆ := coefficient he 5
  have hz (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (hm.trans_lt hi)
  have hw (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  simp (disch := decide) only [pair_coeff,Finset.sum_range_succ,Finset.sum_range_zero,GD.radial_coeff,
    hm',ht',hz,hw] at h₁ h₂ h₃ h₄ h₅ h₆
  norm_num [hm',ht'] at h₁ h₂ h₃ h₄ h₅ h₆
  constructor
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄
  · linear_combination h₅
  · linear_combination h₆

end J2.TwoFiftyTwo.Twenty
