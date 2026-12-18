module

public import J2.NinePair.Read
public import J2.Good.Specialize

/-! # The degree-five defect polynomial of a reduced ninefold corner -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial GD Ninefold

namespace Angular

variable {K : Type*} [Field K] {F G D U : K[X]} {c t : K} {i j m p : ℕ}

structure Profile (F G D U : K[X]) : Prop where
  model : Model F G
  root : Root U F G
  left : F.natDegree = 9
  right : G.natDegree = 13
  degree : D.natDegree = 5
  unit : D.coeff 0 = 1
  relation : F*(22*D+GD.radial D)-3*GD.radial F*D = 22*G

theorem theta_gap (h : Model F G) : X^22 ∣ theta 3 2 F G := by
  have ht := theta_dvd (m := 3) (n := 1) (f := F) (show X^22 ∣ G^2-F^3 from h.agree)
  rw [theta_power _ _ 3 (by decide : 0 < 2),xpow_cancel (by
    rw [eval_pow,← coeff_zero_eq_eval_zero,h.right,one_pow]; exact one_ne_zero)] at ht
  exact ht

private theorem top (h : Model F G) (hf : F.natDegree = 9) (hg : G.natDegree = 13) :
    theta 3 2 F G = C (F.coeff 9*G.coeff 13)*X^22 := by
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  by_cases hi : i = 22
  · subst i
    have ht := theta_top 3 2 F G
    rw [leadingCoeff,leadingCoeff,hf,hg] at ht
    norm_num at ht ⊢
    linear_combination ht
  rw [ite_eq_right hi,mul_zero]
  rcases lt_or_gt_of_ne hi with hl|hl
  · exact X_pow_dvd_iff.mp (theta_gap h) _ hl
  exact coeff_eq_zero_of_natDegree_lt ((theta_le ..).trans_lt (by omega))

theorem profile (h : Model F G) (hr : Root U F G)
    (hf : F.natDegree = 9) (hg : G.natDegree = 13) :
    22*NinePair.defect F G = F.coeff 9*G.coeff 13 ∧ NinePair.defect F G ≠ 0 ∧
      ∃ D, Profile F G D U := by
  obtain ⟨T,hT⟩ := (show X^22 ∣ F^3-G^2 from dvd_sub_comm.mp h.agree)
  let J := F.coeff 9*G.coeff 13
  have he : F*(X*derivative (F^3-G^2))-3*(X*derivative F)*(F^3-G^2) = G*(C J*X^22) := by
    rw [← top h hf hg]
    norm_num [theta,GD.radial,derivative_pow,map_ofNat]
    ring
  rw [hT,derivative_mul,derivative_pow] at he
  have hh : F*(22*T+GD.radial T)-3*GD.radial F*T = G*C J := by
    apply mul_left_cancel₀ (pow_ne_zero 22 (X_ne_zero (R := K)))
    norm_num [map_ofNat] at he
    unfold GD.radial
    linear_combination he
  have hm : T.coeff 0 = NinePair.defect F G := by
    rw [NinePair.defect,hT,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
  have hF : F ≠ 0 := fun e => by simp [e] at hf
  have hG : G ≠ 0 := fun e => by simp [e] at hg
  have hj : J ≠ 0 := by
    unfold J
    rw [← hf,← hg,coeff_natDegree,coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hF) (leadingCoeff_ne_zero.mpr hG)
  have hd : 22*T.coeff 0 = J := by
    have hx := congrArg (eval 0) hh
    have h₁ := h.left
    have h₂ := h.right
    rw [coeff_zero_eq_eval_zero] at h₁ h₂ ⊢
    simpa [GD.radial,h₁,h₂] using hx
  have hn := right_ne_zero_of_mul (hd.trans_ne hj)
  have ht : T.natDegree = 5 := by
    have h₁ : (F^3-G^2).natDegree = 27 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow,natDegree_pow,hf,hg]; decide),
        natDegree_pow,hf]
    have h₂ : T ≠ 0 := by intro e; simp [hT,e] at h₁
    rw [hT,natDegree_mul (pow_ne_zero _ X_ne_zero) h₂,natDegree_X_pow] at h₁
    omega
  refine ⟨by rw [← hm]; exact hd,hm.symm.trans_ne hn,C (T.coeff 0)⁻¹*T,h,hr,hf,hg,?_,?_,?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hn),ht]
  · rw [coeff_C_mul,inv_mul_cancel₀ hn]
  have hJ : C J = 22*C (T.coeff 0) := by rw [← hd,map_mul,map_ofNat]
  have hi : C (T.coeff 0)⁻¹*C (T.coeff 0) = 1 := by
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  rw [hJ] at hh
  unfold GD.radial at hh ⊢
  rw [derivative_C_mul]
  linear_combination C (T.coeff 0)⁻¹*hh+22*G*hi

end Angular

end J2.Twenty375
