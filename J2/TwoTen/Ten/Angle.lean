module

public import J2.TwoTen.Ten.System
public import J2.OneEighty.QuintColumn
public import J2.Poles.SquareLaw

/-! # The residue of the square divided by the second coordinate at each quintuple point -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten

namespace Angle
open Polynomial

variable {K : Type*} [Field K] {A B R : Polynomial K} {u L : K}

theorem gapA (h : EndForm 3 5 5 3 A B u L) (i : ℕ) (hi : ¬ (i ≤ 15 ∧ 3 ∣ i)) :
    A.coeff i = 0 := by
  by_cases he : 15 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt he)
  exact h.first i (by omega) (by omega)

theorem gapB (h : EndForm 3 5 5 3 A B u L) (i : ℕ) (hi : ¬ (i ≤ 25 ∧ 3 ∣ i-1 ∧ 0 < i)) :
    B.coeff i = 0 := by
  by_cases he : 25 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt he)
  exact h.second i (by omega) (by omega)

variable [CharZero K]

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3500 in
theorem read (h : EndForm 3 5 5 3 A B 1 L) (hn : L ≠ 0) :
    System (A.coeff 12) (A.coeff 9) (A.coeff 6) (A.coeff 3) (A.coeff 0)
      (B.coeff 22) (B.coeff 19) (B.coeff 16) (B.coeff 13)
      (B.coeff 10) (B.coeff 7) (B.coeff 4) (B.coeff 1) ∧ A.coeff 0 ≠ 0 := by
  have hj : 3*(A*derivative B)-5*(derivative A*B) = C L := by
    simpa [mul_assoc] using h.eqn
  have ha : A.coeff 15 = 1 := h.leadA.trans (one_pow _)
  have hb : B.coeff 25 = 1 := h.leadB.trans (one_pow _)
  have e0 := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e3 := congrArg (fun p : Polynomial K => p.coeff 3) hj
  have e6 := congrArg (fun p : Polynomial K => p.coeff 6) hj
  have e9 := congrArg (fun p : Polynomial K => p.coeff 9) hj
  have e12 := congrArg (fun p : Polynomial K => p.coeff 12) hj
  have e15 := congrArg (fun p : Polynomial K => p.coeff 15) hj
  have e18 := congrArg (fun p : Polynomial K => p.coeff 18) hj
  have e21 := congrArg (fun p : Polynomial K => p.coeff 21) hj
  have e24 := congrArg (fun p : Polynomial K => p.coeff 24) hj
  have e27 := congrArg (fun p : Polynomial K => p.coeff 27) hj
  have e30 := congrArg (fun p : Polynomial K => p.coeff 30) hj
  have e33 := congrArg (fun p : Polynomial K => p.coeff 33) hj
  have e36 := congrArg (fun p : Polynomial K => p.coeff 36) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e0 e3 e6 e9 e12 e15 e18 e21 e24 e27 e30 e33 e36
  norm_num at e0 e3 e6 e9 e12 e15 e18 e21 e24 e27 e30 e33 e36
  simp (disch := decide) only [gapA h,gapB h,ha,hb,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,one_mul,mul_one] at e0 e3 e6 e9 e12 e15 e18 e21 e24 e27 e30 e33 e36
  refine ⟨?_,fun hz => hn (by simpa [hz] using e0.symm)⟩
  constructor
  · linear_combination e36/3
  · linear_combination e33/3
  · linear_combination e30/3
  · linear_combination e27/3
  · linear_combination e24/3
  · linear_combination e21/3
  · linear_combination e18/3
  · linear_combination e15/3
  · linear_combination e12/3
  · linear_combination e9/3
  · linear_combination e6/3
  · linear_combination e3/3

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 2600 in
theorem pole_normalized (h : EndForm 3 5 5 3 A B 1 L) (hn : L ≠ 0)
    (hd : R.degree < 25) (hr : R.coeff 24 = 0) (hv : B ∣ A^2-R) : False := by
  obtain ⟨hs,he⟩ := read h hn
  obtain ⟨T,hT⟩ := hv
  have hm : B.natDegree = 25 := h.db
  have hm' : (A^2).natDegree = 25+5 := by rw [natDegree_pow,h.da]
  have hl := Poles.Square.quotient_bound hm (by decide) hm' hd hT
  have ht (i : ℕ) (hi : 5 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hz := (degree_lt_iff_coeff_zero R 25).mp hd
  have ha : A.coeff 15 = 1 := h.leadA.trans (one_pow _)
  have hb : B.coeff 25 = 1 := h.leadB.trans (one_pow _)
  rw [pow_two] at hT
  have t₀ := congrArg (fun p : Polynomial K => p.coeff 30) hT
  have t₁ := congrArg (fun p : Polynomial K => p.coeff 27) hT
  have t₂ := congrArg (fun p : Polynomial K => p.coeff 24) hT
  simp only [coeff_sub,coeff_product,Finset.sum_range_succ] at t₀ t₁ t₂
  norm_num at t₀ t₁ t₂
  simp (disch := decide) only [gapA h,gapB h,ha,hb,ht,hz,hr,zero_mul,mul_zero,add_zero,
    zero_add,sub_zero,one_mul,mul_one] at t₀ t₁ t₂
  have e₀ : T.coeff 5 = 1 := t₀.symm
  have h₁ := hs.m1
  have h₂ := hs.m2
  rw [e₀] at t₁ t₂
  have e₁ : T.coeff 2 = A.coeff 12/3 := by linear_combination -t₁+h₁/3
  rw [e₁] at t₂
  apply hs.test he
  linear_combination 9*t₂-3*h₂/2-2*A.coeff 12*h₁

theorem pole (h : EndForm 3 5 5 3 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hd : R.degree < 25) (hr : R.coeff 24 = 0) (hv : B ∣ A^2-R) : False := by
  have h₁ := inv_ne_zero (pow_ne_zero 3 hu)
  have h₂ := inv_ne_zero (pow_ne_zero 5 hu)
  apply pole_normalized (h.normalize hu) (mul_ne_zero (mul_ne_zero hn h₁) h₂)
    (R := R*C (((u^3)⁻¹)^2)) (by rw [degree_mul_C (pow_ne_zero _ h₁)]; exact hd)
    (by rw [coeff_mul_C,hr,zero_mul])
  obtain ⟨T,hT⟩ := hv
  refine ⟨C (u^5)*T*C (((u^3)⁻¹)^2),?_⟩
  have h₃ : C (u^5)⁻¹*C (u^5) = 1 := by rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hu),map_one]
  rw [mul_pow,← map_pow]
  linear_combination C (((u^3)⁻¹)^2)*hT - B*T*C (((u^3)⁻¹)^2)*h₃

end Angle

end J2.TwoTen.Ten
