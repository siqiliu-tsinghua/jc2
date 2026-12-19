module

public import J2.ThreeEightyFour.TripleSquare

/-! # The second coefficient and the two possible normalized values -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles TwoForty.First

variable {K : Type*} [Field K] [CharZero K]
    {P Q E F : Plane K} {J u v b : K}

def shade (u v b : K) := 2*b/(3*v^2*u)-1

theorem Corner.normal (h : Corner J u v b) :
    3*(shade u v b+1)*v^2*u = 2*b := by
  have hu := h.unit
  have hv := h.ne.1
  unfold shade
  field_simp
  ring

theorem Corner.roots (h : Corner J u v b) :
    3*(shade u v b)^2-6*shade u v b+1 = 0 := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 h.ne.1) (pow_ne_zero 2 h.unit))
  linear_combination (3*(shade u v b+1)*v^2*u+2*b-12*v^2*u)*h.normal/3+2*h.quad/3

theorem Corner.invariant (h : Corner J u v b) :
    J = -10*shade u v b*u^2*v^5 := by
  linear_combination h.source +
    v*(3*(shade u v b+1)*v^2*u+2*b-2*v^2*u)*h.normal/3 - v^5*u^2*h.roots

def rem (u v b : K) :=
  term 1 (1:K)*(second u v b)^2-(first u v b)^2*(term 7 (u^2)+term 3 (2*u*v))

set_option maxHeartbeats 800000 in
omit [CharZero K] in
theorem rem_low : (rem u v b).natDegree ≤ 17 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  simp only [rem,first,second,sq,add_mul,mul_add,term_mul,coeff_sub,coeff_add,term_coeff]
  norm_num
  have h1 : i ≠ 1 := by omega
  have h5 : i ≠ 5 := by omega
  have h9 : i ≠ 9 := by omega
  have h13 : i ≠ 13 := by omega
  have h17 : i ≠ 17 := by omega
  simp only [ite_eq_right h1,ite_eq_right h5,ite_eq_right h9,ite_eq_right h13,
    ite_eq_right h17,add_zero]
  split_ifs <;> ring

set_option maxHeartbeats 800000 in
theorem Corner.rem_top (h : Corner J u v b) :
    (rem u v b).coeff 17 = shade u v b*v^2*(u^3)^2 := by
  simp only [rem,first,second,sq,add_mul,mul_add,term_mul,coeff_sub,coeff_add,term_coeff]
  norm_num
  linear_combination -u^5*h.normal/3

theorem Face.amplitude (h : Face E F J u v b) :
    Amplitude ((first u v b)^2) (X*(second u v b)^2) (shade u v b*v^2) := by
  have hd : (first u v b).natDegree = 9 := h.one ▸ h.degree
  have hl : (first u v b).leadingCoeff = u^3 := by
    rw [leadingCoeff,hd,← h.one,h.left.2]
  refine ⟨rem u v b,?_,?_,?_⟩
  · rw [natDegree_pow,hd]
    exact lt_of_le_of_lt rem_low (by decide)
  · rw [natDegree_pow,hd,leadingCoeff_pow,hl]
    exact h.toCorner.rem_top
  · rw [rem,show term 1 (1:K) = X by simp [term],sub_sub_cancel]
    exact dvd_mul_right _ _

end J2.ThreeEightyFour.TripleColumn
