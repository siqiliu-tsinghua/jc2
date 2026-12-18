module

public import J2.Split360.Light

/-! # Clearing the three finite horizontal places -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {f g p q : K[X]} {a b e t : K} {m n i k : ℕ}

theorem dist (hf : f ≠ 0) (hh : X^m ∣ f.comp (X+C t)) : m ≤ f.rootMultiplicity t := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact xt_of_dvd (mt comp_X_add_C_eq_zero_iff.mp hf) hh

theorem finite (hb : b ≠ 0) (he : e ≠ 0) (heb : e ≠ b)
    (h₀ : X^m ∣ f.comp (X+C 0)) (h₁ : X^m ∣ f.comp (X+C b)) (h₂ : X^n ∣ f.comp (X+C e)) :
    (X-C e)^n*pair b^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf];exact dvd_zero _
  rw [pair,mul_pow,mul_comm]
  exact three_dvd hf hb he heb.symm (dist hf h₀) (dist hf h₁) (dist hf h₂)

theorem weight (hb : b ≠ 0) (he : e ≠ 0) (heb : e ≠ b)
    (h₀ : X^m ∣ f.comp (X+C 0)) (h₁ : X^m ∣ f.comp (X+C b)) (h₂ : X^n ∣ f.comp (X+C e))
    (hd : f.natDegree ≤ n+2*m+k) :
    ∃ p : K[X], f = (X-C e)^n*pair b^m*p ∧ p.natDegree ≤ k := by
  obtain ⟨p,rfl⟩ := finite hb he heb h₀ h₁ h₂
  refine ⟨p,rfl,?_⟩
  by_cases hp : p = 0
  · simp [hp]
  have hm := (monic_X_sub_C e).pow n
  have hj := (monic_X.mul (monic_X_sub_C b)).pow m
  unfold pair at hd
  rw [natDegree_mul (hm.mul hj).ne_zero hp,hm.natDegree_mul hj,natDegree_pow,natDegree_pow,
    monic_X.natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X] at hd
  omega

theorem untwist (hf : f = (X-C e)^n*g*p) (hn : (f.comp (X+C e)).coeff n ≠ 0) :
    p.eval e ≠ 0 := by
  rw [hf,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_assoc,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_comp,eval_comp,eval_add,eval_X,eval_C,zero_add] at hn
  exact right_ne_zero_of_mul hn

theorem cancel_row (hf : f ≠ 0) (hg : g ≠ 0) {L H : K[X]}
    (hz : p = f^29*g^205*L) (hu : q = f^58*g^410*H) :
    f^58 ∣ 21*q-p^2 ∧ (f^58*g^411 ∣ 21*q-p^2 → g ∣ 21*H-L^2) := by
  have he : 21*q-p^2 = f^58*g^410*(21*H-L^2) := by rw [hz,hu];ring
  rw [he,show f^58*g^411 = f^58*g^410*g by ring]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,fun h =>
    (mul_dvd_mul_iff_left (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg))).mp h⟩

end J2.Split360
