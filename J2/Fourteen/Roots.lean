module

public import J2.Fourteen.Delta

/-! # Units in the fourth-root expansion of each reduced mother -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Good GD

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

theorem term₁ (t : K) :
    Agree 16 (1*(1+tail5 (-1) (1-t) (2*t-1))*sparse 1 t) (1^5) := by
  refine ⟨X^4*(3*C t-1-(C t)^2+X^5*(2*(C t)^2-C t)),?_⟩
  simp only [tail5,sparse,map_neg,map_one,map_sub,map_mul,map_ofNat]
  ring

theorem term₂ (t : K) :
    Agree 16 ((1+X)*(1+tail5 (-t) (t^2) (-(t^3)))*((1+X)^4*bar t)) ((1+X)^5) := by
  refine ⟨-X^4*(1+X)^5*(C t)^4,?_⟩
  simp only [tail5,bar,map_neg,map_pow]
  ring

variable [CharP K 5]

theorem term₃ (t : K) :
    Agree 16 ((1+X)^2*(1+tail5 (1-t) (t^2-t) (t^2-t^3))*((1+X)^3*bar t)) (((1+X)^2)^5) := by
  have he : ((1+X:K[X])^2)^5 = (1+X)^5*(1+X^5) := by
    rw [show ((1+X:K[X])^2)^5 = (1+X)^5*(1+X)^5 by ring,add_pow_char _ _ 5,one_pow]
  refine ⟨X^4*(1+X)^5*((C t)^3-(C t)^4),?_⟩
  rw [he]
  simp only [tail5,bar,map_one,map_sub,map_pow]
  ring

theorem first_nz (ht : t = 0 ∨ t = -1 ∨ t^2+3*t+3 = 0) :
    2*t-1+4*(-1)*(1-t)+2*(-1)^3 ≠ 0 := by
  intro he
  have hh : t = 2 := by linear_combination he + (1-t)*five K
  subst t
  have h₂ : (2:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  have h₃ : (3:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 3) (by decide)
  rcases ht with ht|ht|ht
  · exact h₂ ht
  · apply h₃; linear_combination ht
  · apply h₃; linear_combination ht-2*five K

theorem Mark.units {w U : K[X]} (hm : Mark f) (hw : w.eval 0 = 1)
    (h : Agree 16 (w^4) f) (hu : U.natDegree ≤ 3) (hu' : Agree 4 w U) :
    w.coeff 5 ≠ 0 ∧ (cross U (w-U)).coeff 15 ≠ 0 := by
  have h₂ : (2:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide)
  have h₃ : (3:K) ≠ 0 := by simpa using natCast_nonzero (K := K) (p := 5) (by decide : 0 < 3) (by decide)
  have hb : (1+X:K[X])^5 = 1+X^5 := by rw [add_pow_char _ _ 5,one_pow]
  cases hm with
  | first t ht hf =>
    subst f
    obtain ⟨e,e'⟩ := read_tail hw h hu hu' (g := 1) (by simp) (by simp) (term₁ t)
    rw [e,e']
    simpa [coeff_one] using first_nz ht
  | second t ht hf =>
    subst f
    obtain ⟨e,e'⟩ := read_tail hw h hu hu' (g := 1+X) (by simp) (by compute_degree!) (term₂ t)
    rw [e,e',hb]
    norm_num [coeff_one,coeff_X_pow]
    rcases ht with rfl|rfl
    · refine ⟨one_ne_zero,fun he => one_ne_zero (α := K) ?_⟩
      linear_combination he+five K
    · refine ⟨h₃,fun he => h₂ ?_⟩
      linear_combination -he-32*five K
  | third t ht hf =>
    subst f
    obtain ⟨e,e'⟩ := read_tail hw h hu hu' (g := (1+X)^2) (by simp)
      (by compute_degree!) (term₃ t)
    have he : ((1+X:K[X])^2)^5 = 1+C 2*X^5+X^10 := by
      rw [show ((1+X:K[X])^2)^5 = ((1+X)^5)^2 by ring,hb,map_ofNat]
      ring
    rw [e,e',he]
    norm_num [coeff_one,coeff_X_pow,coeff_C_mul_X_pow]
    rcases ht with rfl|rfl
    · refine ⟨by simp,fun he => h₂ ?_⟩
      linear_combination he-five K
    · refine ⟨fun he => h₂ ?_,fun he => one_ne_zero (α := K) ?_⟩
      · linear_combination -he
      · linear_combination -he-11*five K

end J2.Fourteen
