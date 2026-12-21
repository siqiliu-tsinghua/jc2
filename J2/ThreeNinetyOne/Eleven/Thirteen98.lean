module

public import J2.ThreeNinetyOne.Eleven.SepticJoint

/-! # The extra top-row coefficient in characteristic zero -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

/-- Extracting the top row does not require the nonvanishing of its source. -/
theorem top (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hf : Agree 49 (h^4) f) (hg : Agree 49 (h^5) g) :
    ∃ a : K, theta 5 4 f g = C a * X^49 := by
  have ht : Agree 49 (theta 5 4 f g) (theta 5 4 (h^4) (h^5)) :=
    ((Agree.refl _).mul (hf.symm.radial.mul hg.symm)).sub
      ((Agree.refl _).mul (hf.symm.mul hg.symm.radial))
  have hz : theta 5 4 (h^4) (h^5) = 0 := by
    simp only [theta,GD.radial,derivative_pow,map_natCast]
    push_cast
    ring
  rw [hz] at ht
  refine ⟨(theta 5 4 f g).coeff 49,?_⟩
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split
  · subst i
    rw [mul_one]
  rw [mul_zero]
  rcases lt_or_gt_of_ne (show i ≠ 49 by omega) with hi|hi
  · rw [ht.coeff hi,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((theta_le _ _ _ _).trans_lt (by omega))

theorem first_coeff (hf : X^49 ∣ f) (g : K[X]) :
    (f*g).coeff 49 = f.coeff 49 * g.coeff 0 := by
  obtain ⟨w,rfl⟩ := hf
  rw [mul_assoc,show 49 = 0+49 from rfl,coeff_X_pow_mul,coeff_X_pow_mul]
  simp [coeff_zero_eq_eval_zero]

theorem differentiated (ht : theta 5 4 f g = C a*X^49) :
    GD.radial ((f^5-g^4)*g^45) = C a * (X^49*(f^4*g^44)) +
      49 * ((f^5-g^4)*(GD.radial g*g^44)) := by
  rw [← mul_assoc,← ht]
  simp only [GD.radial,theta,derivative_mul,map_sub,derivative_pow,map_natCast]
  push_cast
  ring

/-- The coefficient at degree 98 after division by 49. -/
def check98 (f g : K[X]) :=
  2*((f^5-g^4)*g^45).coeff 98 - (f^5-g^4).coeff 49*(f^4*g^44).coeff 49 -
    ((f^5-g^4)*(GD.radial g*g^44)).coeff 98

theorem vanished [CharZero K] (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hh : h.coeff 0 = 1) (hf : Agree 49 (h^4) f) (hg : Agree 49 (h^5) g) :
    check98 f g = 0 := by
  have hd : X^49 ∣ f^5-g^4 := by
    have he := hf.symm.pow 5
    rw [← pow_mul,show 4*5 = 5*4 from rfl,pow_mul] at he
    exact he.trans (hg.pow 4)
  obtain ⟨a,ht⟩ := top df dg hf hg
  have he (i : ℕ) := congrArg (fun r : K[X] => r.coeff (i+49)) (differentiated ht)
  have ha := he 0
  have hb := he 49
  have h₁ : f.coeff 0 = 1 := by
    rw [← hf.coeff (by decide),coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hh,one_pow]
  have h₂ : g.coeff 0 = 1 := by
    rw [← hg.coeff (by decide),coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hh,one_pow]
  simp only [radial_coeff,coeff_add,coeff_C_mul,coeff_X_pow_mul,coeff_ofNat_mul] at ha hb
  simp only [zero_add,first_coeff hd] at ha
  have h₃ : (GD.radial g).coeff 0 = 0 := by simp [radial_coeff]
  rw [coeff_zero_eq_eval_zero] at h₁ h₂ h₃
  simp only [coeff_zero_eq_eval_zero,eval_mul,eval_pow,h₁,h₂,h₃,one_pow,
    mul_zero,add_zero,mul_one] at ha
  norm_num at ha hb
  rw [← ha] at hb
  rw [check98,coeff_sub]
  linear_combination hb/49

end Thirteen

end J2.ThreeNinetyOne.Eleven
