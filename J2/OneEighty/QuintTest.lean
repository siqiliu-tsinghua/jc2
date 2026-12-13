module

public import J2.OneEighty.QuintColumn
public import J2.Poles.SquareLaw

/-! # The order-two fourth-root and the order-four residue tests -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u L : K}

theorem root (h : EndForm 4 5 5 4 A B u L) (hu : u ≠ 0) (hn : L ≠ 0) :
    8*A.coeff 12*u^4 ≠ 3*A.coeff 16^2 := by
  obtain ⟨hs,he⟩ := read (h.normalize hu)
    (mul_ne_zero (mul_ne_zero hn (inv_ne_zero (pow_ne_zero _ hu))) (inv_ne_zero (pow_ne_zero _ hu)))
  intro heq
  apply hs.resolve.1.root he
  rw [coeff_mul_C,coeff_mul_C]
  field_simp
  linear_combination heq

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 3500 in
theorem pole_normalized (h : EndForm 4 5 5 4 A B 1 L) (hn : L ≠ 0)
    (hd : R.degree < 25) (hr : R.coeff 24 = 0) (hv : B ∣ A^2-R) : False := by
  obtain ⟨hs,he⟩ := read h hn
  obtain ⟨hh,h₁,h₂,h₃,h₄⟩ := hs.resolve
  obtain ⟨T,hT⟩ := hv
  have hm : B.natDegree = 25 := h.db
  have hm' : (A^2).natDegree = 25+15 := by rw [natDegree_pow,h.da]
  have hl := Poles.Square.quotient_bound hm (by decide) hm' hd hT
  have ht (i : ℕ) (hi : 15 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hz := (degree_lt_iff_coeff_zero R 25).mp hd
  have ha : A.coeff 20 = 1 := h.leadA.trans (one_pow _)
  have hb : B.coeff 25 = 1 := h.leadB.trans (one_pow _)
  rw [pow_two] at hT
  have t₀ := congrArg (fun p : Polynomial K => p.coeff 40) hT
  have t₁ := congrArg (fun p : Polynomial K => p.coeff 36) hT
  have t₂ := congrArg (fun p : Polynomial K => p.coeff 32) hT
  have t₃ := congrArg (fun p : Polynomial K => p.coeff 28) hT
  have t₄ := congrArg (fun p : Polynomial K => p.coeff 24) hT
  simp only [coeff_sub,coeff_product,Finset.sum_range_succ] at t₀ t₁ t₂ t₃ t₄
  norm_num at t₀ t₁ t₂ t₃ t₄
  simp (disch := decide) only [gapA h,gapB h,ha,hb,ht,hz,hr,zero_mul,mul_zero,add_zero,
    zero_add,sub_zero,one_mul,mul_one] at t₀ t₁ t₂ t₃ t₄
  have e₀ : T.coeff 15 = 1 := t₀.symm
  rw [e₀,h₁] at t₁
  have e₁ : T.coeff 11 = 3*A.coeff 16/4 := by linear_combination -t₁
  rw [e₀,e₁,h₁,h₂] at t₂
  have e₂ : T.coeff 7 = -3*A.coeff 16^2/32 + 3*A.coeff 12/4 := by linear_combination -t₂
  rw [e₀,e₁,e₂,h₁,h₂,h₃] at t₃
  have e₃ : T.coeff 3 = 5*A.coeff 16^3/128 - 3*A.coeff 16*A.coeff 12/16 + 3*A.coeff 8/4 := by
    linear_combination -t₃
  rw [e₀,e₁,e₂,e₃,h₁,h₂,h₃,h₄] at t₄
  apply hh.pole he
  linear_combination 2048/3*t₄

theorem pole (h : EndForm 4 5 5 4 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hd : R.degree < 25) (hr : R.coeff 24 = 0) (hv : B ∣ A^2-R) : False := by
  have h₁ := inv_ne_zero (pow_ne_zero 4 hu)
  have h₂ := inv_ne_zero (pow_ne_zero 5 hu)
  apply pole_normalized (h.normalize hu) (mul_ne_zero (mul_ne_zero hn h₁) h₂)
    (R := R*C (((u^4)⁻¹)^2)) (by rw [degree_mul_C (pow_ne_zero _ h₁)]; exact hd)
    (by rw [coeff_mul_C,hr,zero_mul])
  obtain ⟨T,hT⟩ := hv
  refine ⟨C (u^5)*T*C (((u^4)⁻¹)^2),?_⟩
  have h₃ : C (u^5)⁻¹*C (u^5) = 1 := by rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hu),map_one]
  rw [mul_pow,← map_pow]
  linear_combination C (((u^4)⁻¹)^2)*hT - B*T*C (((u^4)⁻¹)^2)*h₃

end J2.OneEighty.Quint
