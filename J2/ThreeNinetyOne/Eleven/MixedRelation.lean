module

public import J2.ThreeNinetyOne.Eleven.Nonzero
public import J2.ThreeNinetyOne.Eleven.MixedProof

/-! # Contraction in the presence of two exceptional positions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Mixed
open Polynomial Good
local notation "L" => Good.linear

variable {K : Type*} [Field K] [CharP K 7] {a b c : K}
    {f g l r t : K[X]}

theorem common (h : Model f g l) (hn : a ≠ b)
    (he : f^5*L b^49 = g^4*L a^49) : l*L b^49 = g^4 := by
  obtain ⟨k,hk⟩ := h.eqn
  have hx : l*L b^49*C k = g^4*C (a^49-b^49) := by
    apply mul_right_cancel₀ (pow_ne_zero 49 (X_ne_zero (R:=K)))
    rw [map_sub]
    rw [line_pow,line_pow] at he
    rw [line_pow]
    linear_combination he-(1+C (b^49)*X^49)*hk
  have hi := congrArg (fun p : K[X] => p.coeff 0) hx
  rw [coeff_mul_C,unit_origin_mul h.l0 (unit_origin_pow (linear_zero b) 49),
    coeff_mul_C,unit_origin_pow h.g0,one_mul,one_mul] at hi
  have hj : a^49-b^49 ≠ 0 := by
    rw [show 49 = 7^2 from rfl,← sub_pow_char_pow _ _ 2 (p:=7)]
    exact pow_ne_zero _ (sub_ne_zero.mpr hn)
  rw [hi] at hx
  exact mul_right_cancel₀ (C_ne_zero.mpr hj) hx

omit [CharP K 7] in
theorem differential (u : K[X]) (b : K) :
    let W := u*L b
    let T := u*L b^2
    (W+X*derivative W)*T-X*derivative T*W = u*T := by
  simp only [linear,derivative_mul,derivative_add,derivative_one,derivative_C,
    derivative_X,derivative_pow]
  norm_num
  simp only [map_ofNat]
  ring

theorem contract_pair {S : K[X]} (hS : S.coeff 0 = 1) (h : Model f g l) (hn : a ≠ b)
    (hf : f = L a^13*L b^3*S^4) (hg : g = L a^4*L b^16*S^5) :
    contract 49 (L a^32*L b^30*S^40) = twist (S) := by
  let r := L a^4*L b^14*S^4
  let t := r*S
  have hx := common h hn (by rw [hf,hg]; ring)
  have ht : g = t*L b^2 := by rw [hg]; unfold t r; ring
  have hw : l*g^45 = (t*L b)^49 := by
    apply mul_right_cancel₀ (pow_ne_zero 49 (linear_ne b))
    rw [mul_right_comm,hx,← pow_add,← mul_pow,mul_assoc,← pow_two,← ht]
  obtain ⟨_,hr⟩ := h.rel
  rw [hw,← power,contract_expand 49 (by decide)] at hr
  have hb : twist (L b) = L (b^49) := by
    simp only [twist,linear,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      map_C,map_X,iterateFrobenius_def]
    rfl
  unfold twist at hb
  have he : twist g = twist t*L (b^49)^2 := by
    rw [ht,twist,Polynomial.map_mul,Polynomial.map_pow,hb]
  have hy : twist (t*L b) = twist t*L (b^49) := by
    rw [twist,Polynomial.map_mul,hb]
  have hz : contract 49 (f^4*g^44) = twist t := by
    apply mul_right_cancel₀ (ne_zero (twist_zero h.g0))
    rw [← hr,he,hy]
    exact differential _ _
  rw [show f^4*g^44 = (L a^32*L b^30*S^40)*r^49 by rw [hf,hg]; unfold r; ring,
    contract_power,show t = S*r by unfold t; ring] at hz
  rw [show twist (S*r) = twist S*twist r from Polynomial.map_mul _] at hz
  exact mul_right_cancel₀ (ne_zero (twist_zero
    (unit_origin_mul (unit_origin_mul (unit_origin_pow (linear_zero a) 4)
      (unit_origin_pow (linear_zero b) 14)) (unit_origin_pow hS 4)))) hz

theorem contract_mixed (h : Model f g l) (hn : a ≠ b)
    (hf : f = L a^13*L b^3*L c^4) (hg : g = L a^4*L b^16*L c^5) :
    contract 49 (L a^32*L b^30*L c^40) = twist (L c) :=
  contract_pair (linear_zero c) h hn hf hg

end J2.ThreeNinetyOne.Eleven.Mixed
