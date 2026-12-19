module

public import J2.ThreeEightyFour.TwelveTaylor

/-! # The two end slopes contradict the nonzero cubic term -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Check.Exact

variable {K : Type*} [Field K] {R B : K[X]} {u x y : K}

open Jet

theorem Contact.rows (h : Contact R B u) (hx : x = R.coeff 1) (hy : y = (shift R).coeff 1) :
    Form.eval x y u eq0 = 0 ∧ Form.eval x y u eq1 = 0 ∧ Form.eval x y u eq2 = 0 := by
  obtain ⟨hl,hr⟩ := jets h hx hy
  simp only [eq0,eq1,eq2,Form.eval_prod,Form.eval_neg,Form.eval_plus,Form.eval_sub,
    show Form.eval x y u 462 = 462 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 252 = 252 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 126 = 126 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 56 = 56 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 21 = 21 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 6 = 6 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 210 = 210 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 84 = 84 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 28 = 28 by rw [Form.eval_ofNat];norm_num,
    show Form.eval x y u 7 = 7 by rw [Form.eval_ofNat];norm_num,
    hl 0 (by decide),hr 0 (by decide),
    hl 1 (by decide),hr 1 (by decide),
    hl 2 (by decide),hr 2 (by decide),
    hl 3 (by decide),hr 3 (by decide),
    hl 4 (by decide),hr 4 (by decide),
    hl 5 (by decide),hr 5 (by decide),
    hl 6 (by decide),hr 6 (by decide)]
  norm_num [shifted h.dr,Finset.sum_range_succ,Nat.choose]
  exact ⟨by ring,by ring,by ring⟩

variable [CharZero K]

theorem Contact.slope (h : Contact R B u) : R.coeff 1 = u-1 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.rows rfl rfl
  exact Jet.slope h.eighth h₁ h₂ h₃

theorem Contact.turn (h : Contact R B u) :
    Contact (C u⁻¹*R.comp (1-X)) (C (u⁻¹^2)*B.comp (1-X)) u⁻¹ := by
  have hu : u ≠ 0 := by intro he; have := h.eighth; simp [he] at this
  have hd : (1-X : K[X]).natDegree = 1 := by
    rw [← neg_sub X, natDegree_neg,← map_one C,natDegree_X_sub_C]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [natDegree_C_mul (inv_ne_zero hu),natDegree_comp,h.dr,hd]
  · rw [natDegree_C_mul (pow_ne_zero 2 (inv_ne_zero hu)),natDegree_comp,h.db,hd]
  · simp [eval_comp,h.one,hu]
  · simp [eval_comp,h.zero]
  · rw [inv_pow,h.eighth];norm_num
  · obtain ⟨T,hT⟩ := h.right
    rw [mul_pow,← map_pow,← mul_sub,← pow_comp,← sub_comp,hT,mul_comp,pow_comp,
      sub_comp,X_comp,C_comp,map_one,sub_right_comm,sub_self,zero_sub,neg_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨T,hT⟩ := h.left
  rw [mul_pow,← map_pow,← mul_sub,← pow_comp,← sub_comp,hT,mul_comp,pow_comp,
    X_comp,map_one,← neg_sub X,neg_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem Contact.exclude (h : Contact R B u) : False := by
  have hu : u ≠ 0 := by intro he;have := h.eighth;simp [he] at this
  have ht := h.turn.slope
  have he : R.comp (1-X) = (shift R).comp (C (-1)*X) := by
    rw [shift,comp_assoc,add_comp,X_comp,C_comp,map_neg,map_one]
    congr 1
    ring
  rw [coeff_C_mul,he,comp_C_mul_X_coeff,pow_one] at ht
  have hs : (shift R).coeff 1 = u-1 := by
    field_simp at ht
    linear_combination -ht
  obtain ⟨_,hc,_⟩ := cubic_data h h.slope.symm hs.symm
  simp only [cubic,Form.eval_plus,Form.eval_prod,Form.eval_power,Form.eval_sub,Form.eval_third,
    Form.eval_fst,Form.eval_snd,two_value,one_value] at hc
  apply leadingCoeff_ne_zero.mpr (show B ≠ 0 by
    intro he';have := h.db;rw [he',natDegree_zero] at this;contradiction)
  rw [← coeff_natDegree,h.db]
  linear_combination -hc

theorem Column.many [IsAlgClosed K] {P Q : Plane K} {J : K} (h : Column P Q R J) :
    (Poles.group R 3).card = 3 ∨ (Poles.group R 3).card = 4 := by
  have := h.count
  have hh : (Poles.group R 3).card ≠ 2 := by
    intro hn
    obtain ⟨_,_,_,hc⟩ := h.contact hn
    exact hc.exclude
  omega

end J2.ThreeEightyFour.Twelve
