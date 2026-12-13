module

public import J2.Sixfold.Linear.Root

/-! # A square divisor of a constant Euler source must be constant -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial Double.Cubic

variable {K : Type*} [Field K] {b c d e f m k t : Polynomial K} {A w : K}

theorem const_of_dvd (ha : A ≠ 0) (h : f ∣ C A) :
    ∃ v : K, v ≠ 0 ∧ f = C v := by
  have hd := natDegree_le_of_dvd h (C_ne_zero.mpr ha)
  rw [natDegree_C] at hd
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
  refine ⟨_,?_,he⟩
  intro hz
  rw [he,hz,map_zero,zero_dvd_iff] at h
  exact C_ne_zero.mpr ha h

theorem euler_divisor (h : f^2 ∣ d) : f ∣ -3*eulerOp 4 1 d := by
  obtain ⟨p,rfl⟩ := h
  apply dvd_mul_of_dvd_right
  refine ⟨4*f*p-X*(2*derivative f*p+f*derivative p),?_⟩
  norm_num [eulerOp,derivative_mul,derivative_pow,map_ofNat]
  ring

variable [CharZero K]

theorem Rows.nonzero (h : Rows b c d e f m A) : d ≠ 0 := by
  intro hd
  subst d
  have he := h.gap₂
  simp [rem2] at he
  subst e
  have hm := h.next
  have hA := h.an
  simp [j₁,eulerOp,hA] at hm
  subst m
  have ht := h.top
  rw [j₂] at ht
  have hf : f ∣ C A := ht.symm ▸ euler_divisor (by
    simp only [rem0,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,sub_zero,zero_sub]
    exact dvd_neg.mpr (dvd_mul_left _ _))
  obtain ⟨v,hv,rfl⟩ := const_of_dvd h.an hf
  have hh := h.mark
  simp only [eval_zero,eval_C] at hh
  exact zero_case hv hh

theorem Rows.shape (h : Rows b c d e f m A) :
    ∃ k t : Polynomial K, b = 2*k-3*t^2 ∧ c = -2*t*(k-t^2) ∧ e = d*t ∧
      f = d*(k-2*t^2) ∧ rem0 c d e f = d^2*k^2 := by
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := factor h.nonzero h.gap₂ h.gap₁
  let k : Polynomial K := C (2:K)⁻¹ * (b+3*t^2)
  have hk : 2*k = b+3*t^2 := by
    rw [show k = _ from rfl,← mul_assoc,← map_ofNat (C : K →+* Polynomial K),← map_mul,
      mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  refine ⟨k,t,by linear_combination -hk,by linear_combination h₂ + t*hk,h₁,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (2:Polynomial K) ≠ 0)
    linear_combination h₃ - d*hk
  · apply mul_left_cancel₀ (by norm_num : (4:Polynomial K) ≠ 0)
    rw [← hk] at h₄
    linear_combination h₄

theorem Rows.fixed (h : Rows b c d e f m A) :
    ∃ v : K, v ≠ 0 ∧ d = C v := by
  obtain ⟨k,_,_,_,_,_,hr⟩ := h.shape
  apply const_of_dvd h.an
  rw [h.top,j₂,hr]
  exact euler_divisor ⟨d-3*k^2,by ring⟩

theorem choice (hw : w ≠ 0)
    (he : C A = -3*eulerOp 4 1 ((C w)^3-3*((C w)^2*k^2))) :
    X*derivative k = 2*k ∨ ∃ z : K, z ≠ 0 ∧ k = C z := by
  have hh : C (A+12*w^3) = -18*(C w)^2*k*(X*derivative k-2*k) := by
    norm_num [eulerOp,derivative_mul,derivative_pow,map_ofNat] at he ⊢
    linear_combination he
  by_cases hz : A+12*w^3 = 0
  · rw [hz,map_zero] at hh
    rcases (mul_eq_zero.mp hh.symm) with h|h
    · have := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num)
        (pow_ne_zero _ (C_ne_zero.mpr hw)))
      left; simp [this]
    exact .inl (sub_eq_zero.mp h)
  exact .inr (const_of_dvd hz (by rw [hh]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))

end J2.Sixfold.Linear
