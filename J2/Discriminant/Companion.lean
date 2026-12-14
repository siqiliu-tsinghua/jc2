module

public import J2.Discriminant.Variation
public import J2.GD.Positive.Power

/-! # The degree-q companion to a monic angular pair -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Polynomial GD

variable {K : Type*} [Field K] {A D R : Polynomial K} {J : K} {q : ℕ}

/-- The two linear identities for the low-degree remainder of the cusp powers. -/
structure Companion (q : ℕ) (A D R : Polynomial K) : Prop where
  monic : R.Monic
  degree : R.natDegree = q
  first : theta 3 1 A R-2*A*R = (5*(q:Polynomial K)-2)*D
  second : theta 2 1 D R-2*D*R = (5*(q:Polynomial K)-2)*A^2

variable [CharZero K]

theorem Angle.gap_degree (h : Angle A D J) (ha : A.Monic) (hd : D.Monic)
    (da : A.natDegree = 2*q) :
    A^3-D^2 ≠ 0 ∧ (A^3-D^2).natDegree = q+2 := by
  have ht : theta 3 2 A D = -C J*X^2 := by
    rw [theta_eq]; push_cast; linear_combination -X*h.eqn
  have hp := theta_power A D 3 (by decide : 0 < 2)
  rw [ht,show 2-1 = 1 by rfl,pow_one] at hp
  have hu := mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr h.ne)) (pow_ne_zero 2 X_ne_zero)
  have hn : D^2-A^3 ≠ 0 := by
    intro hz
    rw [hz,theta_eq] at hp
    exact mul_ne_zero h.nb hu (by simpa using hp.symm)
  have hl := monic_difference (ha.pow 3) (hd.pow 2)
    (by rw [natDegree_pow,natDegree_pow,h.db]) hn
  rw [natDegree_pow] at hl
  have hh := (theta_degree (m := 3) (n := 1) h.na hn (by omega)).2
  rw [hp,natDegree_mul h.nb hu,natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr h.ne))
    (pow_ne_zero 2 X_ne_zero),natDegree_neg,natDegree_C,natDegree_X_pow] at hh
  rw [show A^3-D^2 = -(D^2-A^3) by ring, natDegree_neg]
  have := h.db
  exact ⟨neg_ne_zero.mpr hn,by omega⟩

omit [CharZero K] in
theorem Angle.remainder (h : Angle A D J) (hp : A^3-D^2 = X^2*R) :
    theta 3 1 A R-2*A*R = C J*D ∧ theta 2 1 D R-2*D*R = C J*A^2 := by
  have h₁ := theta_power A D 3 (by decide : 0 < 2)
  have h₂ := theta_power D A 2 (by decide : 0 < 3)
  rw [show D^2-A^3 = -(X^2*R) by rw [← hp]; ring] at h₁
  rw [hp] at h₂
  simp only [theta_eq,map_neg,derivative_mul,derivative_pow,derivative_X] at h₁ h₂
  norm_num at h₁ h₂
  simp only [map_ofNat] at h₁ h₂
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K))) <;>
    rw [theta_eq] <;> push_cast
  · linear_combination -h₁ + X*D*h.eqn
  · linear_combination h₂ + X*A^2*h.eqn

theorem Angle.companion (h : Angle A D J) (ha : A.Monic) (hd : D.Monic)
    (da : A.natDegree = 2*q) :
    ∃ R, Companion q A D R := by
  obtain ⟨hn,ht⟩ := h.gap_degree ha hd da
  have hw : X^2 ∣ A^3-D^2 := dvd_sub
    (dvd_trans (pow_dvd_pow X (by decide : 2 ≤ 3)) (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h.za) _))
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h.zb) _)
  obtain ⟨R,hr⟩ := hw
  have hR := right_ne_zero_of_mul (hr.symm.trans_ne hn)
  rw [hr,natDegree_X_pow_mul _ hR] at ht
  have dr : R.natDegree = q := by omega
  obtain ⟨hf,hg⟩ := h.remainder hr
  have he : (5*(q:K)-2)*R.leadingCoeff = J := by
    have db : D.natDegree = A.natDegree+R.natDegree := by have := h.db;omega
    have hh := congrArg (fun f : Polynomial K => f.coeff (A.natDegree+R.natDegree)) hf
    rw [coeff_sub,theta_top,mul_assoc (2:Polynomial K),coeff_ofNat_mul,coeff_mul_degree_add_degree,coeff_C_mul,
      ← db,hd.coeff_natDegree,ha.leadingCoeff,dr,da] at hh
    push_cast at hh
    linear_combination hh
  have hne := leadingCoeff_ne_zero.mpr hR
  have hj : C J = (5*(q:Polynomial K)-2)*C R.leadingCoeff := by
    rw [← he,map_mul,map_sub,map_mul,map_natCast,map_ofNat,map_ofNat]
  refine ⟨C R.leadingCoeff⁻¹*R,?_,by rw [natDegree_C_mul (inv_ne_zero hne),dr],?_,?_⟩
  · rw [Monic.def,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hne]
  all_goals
    apply mul_left_cancel₀ (C_ne_zero.mpr hne)
    rw [theta_scale,show ∀ T : Polynomial K, 2*T*(C R.leadingCoeff⁻¹*R) =
      C R.leadingCoeff⁻¹*(2*T*R) by intro T;ring,← mul_sub,← mul_assoc,← map_mul,
      mul_inv_cancel₀ hne,map_one,one_mul]
  · rw [hf,hj];ring
  · rw [hg,hj];ring

end J2.Discriminant
