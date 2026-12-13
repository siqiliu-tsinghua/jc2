module

public import J2.Sixfold.Quad.Degree
public import J2.HundredEight.FourTerminal

/-! # Coefficients of the two polynomial constraints on a cubic divisor -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad
open Polynomial Twisted

variable {K : Type*} [Field K] {U V W₀ : Polynomial K} {t : K}

structure Divides (x y z a b c d : K) : Prop where
  f₆ : a+16*x = 0
  f₅ : b+a*x+16*y = -56
  f₄ : c+b*x+a*y+16*z = 0
  f₃ : d+c*x+b*y+a*z = 70
  f₂ : d*x+c*y+b*z = 0
  f₁ : d*y+c*z = -35
  f₀ : d*z = 0

structure High (x y z a b c d t u v w : K) : Prop where
  h₈ : u = 256+t
  h₇ : 2*x*u+v = 32*a
  h₆ : (x^2+2*y)*u+2*x*v+w = a^2+32*b-4*t
  h₅ : (2*z+2*x*y)*u+(x^2+2*y)*v+2*x*w = 2*a*b+32*c
  h₄ : (y^2+2*x*z)*u+(2*z+2*x*y)*v+(x^2+2*y)*w = b^2+2*a*c+32*d+6*t

theorem seven_coeff (K : Type*) [Field K] (i : ℕ) :
    (seven K).coeff i = (if i = 7 then 16 else 0)-(if i = 5 then 56 else 0)+
      (if i = 3 then 70 else 0)-(if i = 1 then 35 else 0) := by
  simp [seven,coeff_sub,coeff_add,coeff_ofNat_mul,coeff_X_pow,coeff_X,eq_comm]

theorem extract (hu : U.natDegree = 3) (hv : V.natDegree = 4) (hm : U.Monic)
    (he : U*V = seven K) :
    V.coeff 4 = 16 ∧ Divides (U.coeff 2) (U.coeff 1) (U.coeff 0)
      (V.coeff 3) (V.coeff 2) (V.coeff 1) (V.coeff 0) := by
  have h₁ (i : ℕ) (hi : 3 < i) : U.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  have h₂ (i : ℕ) (hi : 4 < i) : V.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hv.trans_lt hi)
  have h₃ : U.coeff 3 = 1 := hu ▸ hm.coeff_natDegree
  have h (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) he
  have hn := h 7
  have ha := h 6
  have hb := h 5
  have hc := h 4
  have hd := h 3
  have h₄ := h 2
  have h₅ := h 1
  have h₆ := h 0
  norm_num [coeff_product,Finset.sum_range_succ,seven_coeff] at hn ha hb hc hd h₄ h₅ h₆
  simp (disch := decide) only [h₁,h₂,h₃,zero_mul,mul_zero,one_mul,zero_add,add_zero] at hn ha hb hc hd
  rw [hn] at ha hb hc
  exact ⟨hn,by linear_combination ha,by linear_combination hb,by linear_combination hc,
    by linear_combination hd,by linear_combination h₄,by linear_combination h₅,by rw [mul_comm]; exact mul_eq_zero.mpr h₆⟩

theorem qpow (K : Type*) [Field K] :
    (quad K)^4 = X^8-4*X^6+6*X^4-4*X^2+1 := by unfold quad; ring

set_option maxHeartbeats 1700000 in
theorem upper (hu : U.natDegree = 3) (hv : V.natDegree = 4)
    (hw : W₀.natDegree ≤ 2) (hm : U.Monic) (hn : V.coeff 4 = 16)
    (he : (W₀*U^2-V^2-C t*(quad K)^4).natDegree ≤ 3) :
    High (U.coeff 2) (U.coeff 1) (U.coeff 0) (V.coeff 3) (V.coeff 2)
      (V.coeff 1) (V.coeff 0) t (W₀.coeff 2) (W₀.coeff 1) (W₀.coeff 0) := by
  have h₁ (i : ℕ) (hi : 3 < i) : U.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hu.trans_lt hi)
  have h₂ (i : ℕ) (hi : 4 < i) : V.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hv.trans_lt hi)
  have h₃ (i : ℕ) (hi : 2 < i) : W₀.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)
  have h₄ : U.coeff 3 = 1 := hu ▸ hm.coeff_natDegree
  have h₈ := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3 < 8))
  have h₇ := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3 < 7))
  have h₆ := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3 < 6))
  have h₅ := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3 < 5))
  have h₄' := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 3 < 4))
  simp only [sq U,sq V,qpow,coeff_sub,coeff_C_mul] at h₈ h₇ h₆ h₅ h₄'
  norm_num [coeff_add,coeff_sub,coeff_one,coeff_X_pow,coeff_ofNat_mul,coeff_product,Finset.sum_range_succ]
    at h₈ h₇ h₆ h₅ h₄'
  simp (disch := decide) only [h₁,h₂,h₃,h₄,hn,zero_mul,mul_zero,one_mul,zero_add,add_zero]
    at h₈ h₇ h₆ h₅ h₄'
  exact ⟨by linear_combination h₈,by linear_combination h₇,by linear_combination h₆,
    by linear_combination h₅,by linear_combination h₄'⟩

end J2.Sixfold.Quad
