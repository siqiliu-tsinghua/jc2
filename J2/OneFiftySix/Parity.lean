module

public import J2.OneFiftySix.Positive
public import J2.OneFifty.Cube

/-! # The centered degree-six and degree-nine polynomials have opposite parity -/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B : Polynomial K} {a b u v h : K}

theorem zero_odd (h₄ : gap4 a u v h = 0) (h₃ : gap3 b u v h = 0)
    (h₂ : gap2 a b u v h = 0) (h₁ : gap1 a b u v h = 0) (h₀ : gap0 a b u v h ≠ 0) :
    b = 0 ∧ v = 0 := by
  unfold gap4 at h₄
  unfold gap3 at h₃
  unfold gap2 at h₂
  unfold gap1 at h₁
  unfold gap0 at h₀
  have hu : u ≠ 0 := by
    intro he
    subst u
    have hv : v = 0 := by simpa using h₄
    subst v
    have hh : h = 0 := by simpa using h₂
    simp [hh] at h₀
  have hv : v = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination (h₁-3*a*h₃-2*b*h₄)/13
  refine ⟨?_,hv⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  rw [hv] at h₃
  linear_combination h₃

theorem Head.zero (hh : Head A B) (ha : A = sextic a b u v h) :
    b = 0 ∧ v = 0 := by
  have hd := defect_eq a b u v h
  obtain ⟨J,hJ,hj⟩ := hh.jac
  rw [← ha,← hh.positive ha,derivative_mul,derivative_ofNat] at hd
  have he : defect a b u v h = C (2*J) := by
    rw [map_mul,map_ofNat]
    linear_combination 2*hj-hd
  have h₄ := congrArg (fun p : Polynomial K => p.coeff 4) he
  have h₃ := congrArg (fun p : Polynomial K => p.coeff 3) he
  have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) he
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) he
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  simp only [defect,coeff_add,coeff_C_mul_X_pow,coeff_C] at h₄ h₃ h₂ h₁ h₀
  norm_num at h₄ h₃ h₂ h₁ h₀
  exact zero_odd h₄ h₃ h₂ h₁ (fun hz => hJ (by rw [hz] at h₀; linear_combination -h₀/2))

theorem Head.parity (hh : Head A B) : OneFifty.Shape A B := by
  obtain ⟨a,b,u,v,h,ha⟩ := hh.sextic_form
  obtain ⟨rfl,rfl⟩ := hh.zero ha
  refine ⟨hh.ma,hh.mb,hh.da,hh.db,?_,?_,hh.jac⟩
  · intro i h₀ h₂ h₄ h₆
    rw [ha]
    simp only [sextic,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
    split_ifs <;> first | omega | ring
  · intro i h₁ h₃ h₅ h₇ h₉
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    rw [← coeff_ofNat_mul,hh.positive ha]
    simp only [twice,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
    split_ifs <;> first | omega | ring

end J2.OneFiftySix
