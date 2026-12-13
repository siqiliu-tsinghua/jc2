module

public import J2.QuadraticCubic.Rows

/-! # Root orders after clearing the two denominators -/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic.Rows
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A b c B e f j : Polynomial K} {J z : K}
  (h : Rows A b c B e f j J)
include h

omit [CharZero K] in
theorem left_nz : A ≠ 0 := by
  intro ha
  have := h.top
  simp [ha] at this
  exact C_ne_zero.mpr h.source this.symm

omit [CharZero K] in
theorem right_nz : B ≠ 0 := by
  intro hb
  have := h.top
  simp [hb] at this
  exact C_ne_zero.mpr h.source this.symm

omit [CharZero K] in
theorem simple (z : K) : A.rootMultiplicity z + B.rootMultiplicity z ≤ 1 := by
  have he := congrArg (eval z) h.top
  norm_num at he
  by_cases ha : A.eval z = 0
  · rw [ha] at he
    have hA : (derivative A).eval z ≠ 0 := fun hz => h.source (by rw [← he,hz]; ring)
    have hB : B.eval z ≠ 0 := fun hz => h.source (by rw [← he,hz]; ring)
    rw [simple_order ha hA,rootMultiplicity_eq_zero hB]
  rw [rootMultiplicity_eq_zero ha,zero_add]
  by_cases hb : B.eval z = 0
  · have hB : (derivative B).eval z ≠ 0 := fun hz => h.source (by rw [← he,hz,hb]; ring)
    rw [simple_order hb hB]
  rw [rootMultiplicity_eq_zero hb]
  decide

omit [CharZero K] in
theorem sum (hb : b ≠ 0) (z : K) :
    H A b c ≠ 0 ∧ V A b B e f ≠ 0 ∧
    (H A b c).rootMultiplicity z + (V A b B e f).rootMultiplicity z =
      4*b.rootMultiplicity z := by
  have hn := mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr h.source)) (pow_ne_zero 4 hb)
  have hp := h.shift_zero.trans_ne hn
  refine ⟨left_ne_zero_of_mul hp,right_ne_zero_of_mul hp,?_⟩
  rw [← rootMultiplicity_mul hp,h.shift_zero,rootMultiplicity_mul hn,← map_neg,
    rootMultiplicity_C,zero_add,order_pow hb]

theorem order_H (hb : b ≠ 0) (z : K) :
    2*b.rootMultiplicity z ≤ B.rootMultiplicity z + (H A b c).rootMultiplicity z := by
  obtain ⟨hh,_,hs⟩ := h.sum hb z
  let k := b.rootMultiplicity z
  by_contra! hn
  have hv : (X-C z)^(2*k+1) ∣ V A b B e f :=
    (pow_dvd_pow _ (by unfold k; omega)).trans (pow_rootMultiplicity_dvd _ _)
  have hv' : (X-C z)^(2*k) ∣ derivative (V A b B e f) :=
    pow_sub_one_dvd_derivative_of_pow_dvd hv
  have h₁ := (pow_dvd_pow (X-C z) (show 2*k ≤ 2*k+1 by omega)).trans hv
  have h₂ : (X-C z)^(2*k) ∣ b^2 := by
    rw [mul_comm 2 k,pow_mul]
    exact pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd b z) 2
  have he : 3*B*H A b c = 2*A*derivative (V A b B e f) - 5*derivative A*V A b B e f -
      6*C J*b^2 := by linear_combination -h.shift_two
  have hd : (X-C z)^(2*k) ∣ 3*B*H A b c := by
    rw [he]; exact ((hv'.mul_left _).sub (h₁.mul_left _)).sub (h₂.mul_left _)
  have h₃ := mul_ne_zero (by norm_num : (3:Polynomial K) ≠ 0) h.right_nz
  have hu := (le_rootMultiplicity_iff (mul_ne_zero h₃ hh)).mpr hd
  rw [rootMultiplicity_mul (mul_ne_zero h₃ hh),rootMultiplicity_mul h₃,
    rootMultiplicity_eq_zero (show ¬ IsRoot (3:Polynomial K) z by norm_num [IsRoot]),zero_add] at hu
  exact hn.not_ge hu

theorem order_c (hb : b ≠ 0) (hc : derivative c ≠ 0) (z : K) :
    2*b.rootMultiplicity z ≤ (derivative c).rootMultiplicity z + 1 + A.rootMultiplicity z := by
  let a := A.rootMultiplicity z
  let k := b.rootMultiplicity z
  let n := 2*k+a-1
  have ha := h.simple z
  have hh := h.order_H hb z
  have h₁ : (X-C z)^n ∣ H A b c :=
    (pow_dvd_pow _ (by unfold n a k; omega)).trans (pow_rootMultiplicity_dvd _ _)
  have h₂ : (X-C z)^n ∣ 2*A*b*derivative b := by
    have ht := pow_rootMultiplicity_dvd b z
    refine (pow_dvd_pow _ (show n ≤ (a+k)+(k-1) by unfold n; omega)).trans ?_
    rw [pow_add,pow_add]
    exact mul_dvd_mul (mul_dvd_mul ((pow_rootMultiplicity_dvd A z).mul_left _) ht)
      (pow_sub_one_dvd_derivative_of_pow_dvd ht)
  have h₃ : (X-C z)^n ∣ b^2*derivative A := by
    refine (pow_dvd_pow _ (show n ≤ k*2 by unfold n a; omega)).trans ?_
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd b z) 2).mul_right _
  have hd : (X-C z)^n ∣ 4*A^2*derivative c := by
    rw [show 4*A^2*derivative c = H A b c+2*A*b*derivative b-b^2*derivative A by unfold H; ring]
    exact (h₁.add h₂).sub h₃
  have h₄ := mul_ne_zero (by norm_num : (4:Polynomial K) ≠ 0) (pow_ne_zero 2 h.left_nz)
  have hu := (le_rootMultiplicity_iff (mul_ne_zero h₄ hc)).mpr hd
  rw [rootMultiplicity_mul (mul_ne_zero h₄ hc),rootMultiplicity_mul h₄,order_pow h.left_nz,
    rootMultiplicity_eq_zero (show ¬ IsRoot (4:Polynomial K) z by norm_num [IsRoot])] at hu
  unfold n a k at hu
  omega

end J2.QuadraticCubic.Rows
