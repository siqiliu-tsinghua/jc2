module

public import J2.TwoFiftyTwo.Twenty.Jets
public import J2.TwoTwentyEight.Transport

/-! # The clearing and source at the marked sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ} {M : Polynomial K} {m n u w c d : K}

def factor (B : K) := MvPolynomial.C (B⁻¹^2)*center B (denom 2 B)

structure Point (P Q Z : Plane K) (B δ J m n : K) : Prop where
  bn : B ≠ 0
  mn : m ≠ 0
  jn : J ≠ 0
  p : Bound (inward 1 2) P (-14)
  q : Bound (inward 1 2) Q (-21)
  z : Bound (inward 1 2) Z (-14)
  left : entry P 0 14 = m^2
  next : entry P 0 15 = 2*m*n
  right : entry Q 0 21 = m^3
  source : localJac 8 12 P Q =
    x K^17*(MvPolynomial.C J*(y K+MvPolynomial.C B+MvPolynomial.C δ*x K))
  rel : x K^8 ∣ factor B*Q-P*Z
  jets : Jets Z B

theorem Jets.scale (h : Jets Z B) (d : K) : Jets (MvPolynomial.C d*Z) B := by
  constructor <;> simp only [entry_scale]
  · linear_combination d*h.first
  linear_combination d^2*h.second

theorem Mother.factorization (h : Mother L B) :
    ∃ M, L = (X-C B)^7*M ∧ M.eval B ≠ 0 ∧ M.Monic ∧ M.natDegree = 3 := by
  obtain ⟨M,he,hn⟩ := order_factor h.monic.ne_zero B
  rw [h.pole] at he
  have hm := (monic_X_sub_C B).pow 7
  have hm' : M.Monic := by
    have hh := h.monic
    rw [he,Monic,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hh
    exact hh
  have hd := h.degree
  rw [he,natDegree_mul hm.ne_zero hm'.ne_zero,natDegree_pow,natDegree_X_sub_C] at hd
  exact ⟨M,he,hn,hm',by omega⟩

theorem column_entry (h : border P = (head L)^k) (he : L = (X-C B)^7*M) :
    entry (center B P) 0 (7*k) = ((X^2*M).eval B)^k ∧
    entry (center B P) 0 (7*k+1) = (derivative ((X^2*M)^k)).eval B := by
  have hg : head L = (X-C B)^7*(X^2*M) := by rw [head,he,mul_left_comm]
  rw [entry,entry,← border_coeff,← border_coeff,border_center,h,hg,mul_pow,← pow_mul,
    mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hd (p : Polynomial K) : p.coeff 1 = (derivative p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_comp,eval_add,eval_C,eval_X,zero_add,eval_pow,add_comm (7*k),coeff_X_pow_mul,
    hd,derivative_comp]
  simp

theorem Frame.point [CharZero K] [IsAlgClosed K] (h : Frame P Q L B δ J)
    (he : L = (X-C B)^7*M) (hn : M.eval B ≠ 0) :
    ∃ Z, Point (center B P) (center B Q) Z B δ J ((X^2*M).eval B) ((derivative (X^2*M)).eval B) := by
  obtain ⟨Z,hz,hr⟩ := h.clear (k := 2) (by decide)
  have c : Cleared P Q Z B := ⟨hz,hr⟩
  have hw := column_entry h.first he
  refine ⟨MvPolynomial.C (B⁻¹^2)*center B Z,h.mother.bn,by simp [h.mother.bn,hn],h.jn,
    h.heavyP,h.heavyQ,(c.low h).C_mul _,hw.1,?_,(column_entry h.second he).1,?_,?_,
    (c.jets h).scale _⟩
  · rw [show 15 = 7*2+1 from rfl,hw.2,derivative_pow]
    norm_num
  · rw [center,localJac_subst_y,h.eqn]
    simp [y]
  · have ht := c.shift
    rw [map_mul] at ht
    rw [factor,mul_assoc,mul_left_comm (center B P),← mul_sub]
    exact dvd_mul_of_dvd_right ht _

end J2.TwoFiftyTwo.Twenty
