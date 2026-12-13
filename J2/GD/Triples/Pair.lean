module

public import J2.GD.Triples.Law

/-! # The two triple residues cannot add to zero -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
  {a b J c x y v w : K} {L H : Polynomial K}

theorem pair_eq (hj : J ≠ 0)
    (ha : Mark J a) (hb : Mark J b) (he : a*x^2 + b*y^2 = 0) :
    x^4+10*x^2*y^2+y^4 = 0 ∨ x^2+y^2 = 0 := by
  rcases ha.cases hb with rfl|h
  · right
    apply mul_left_cancel₀ (ha.ne hj)
    linear_combination he
  · left
    apply mul_left_cancel₀ (pow_ne_zero 2 (ha.ne hj))
    linear_combination y^4*h + (a*x^2 - b*y^2 + 10*a*y^2)*he

theorem pair_shape (hx : x ≠ 0) (hy : y ≠ 0)
    (hh : (((X-C x)*(X-C y))^5 - H*X^4).natDegree = 2) :
    x^2+y^2 = -2*x*y ∨ x^2+y^2 = -4*x*y := by
  have he := coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide : 2 < 3))
  rw [coeff_sub,coeff_mul_X_pow',ite_eq_right (by decide),sub_zero,mul_pow,
    sub_eq_add_neg,sub_eq_add_neg,← map_neg,← map_neg,coeff_product] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,coeff_X_add_C_pow] at he
  norm_num [Nat.choose] at he
  have h : (x+y)*(x^2+4*x*y+y^2) = 0 := by
    apply mul_left_cancel₀ (show (10:K)*x^2*y^2 ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (pow_ne_zero _ hy))
    linear_combination -he
  rcases mul_eq_zero.mp h with h|h
  · left; linear_combination (x+y)*h
  · right; linear_combination h

theorem pair_no (hx : x ≠ 0) (hy : y ≠ 0) (hj : J ≠ 0)
    (ha : Mark J a) (hb : Mark J b) (he : a*x^2 + b*y^2 = 0)
    (h : x^2+y^2 = -2*x*y ∨ x^2+y^2 = -4*x*y) : False := by
  have hn := mul_ne_zero hx hy
  rcases pair_eq hj ha hb he with hv|hv
  · apply pow_ne_zero 2 hn
    rcases h with h|h
    · linear_combination (hv-(x^2+y^2-2*x*y)*h)/12
    · linear_combination (hv-(x^2+y^2-4*x*y)*h)/24
  · apply hn
    rcases h with h|h
    · linear_combination (h-hv)/2
    · linear_combination (h-hv)/4

theorem pair (hh : H.Monic) (hl : L.Monic) (hd : H.natDegree = 6) (he : L.natDegree = 1)
    (hc : c ≠ 0) (hj : J ≠ 0) (hr : Relation ((X-C a)*(X-C b)) H L c)
    (hv : Law J ((X-C a)*(X-C b)) L a v) (hw : Law J ((X-C a)*(X-C b)) L b w)
    (hs : v+w = 0) : False := by
  have hm := (monic_X_sub_C a).mul (monic_X_sub_C b)
  have h₂ : ((X-C a)*(X-C b)).natDegree = 2 := by
    rw [(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b),natDegree_X_sub_C,natDegree_X_sub_C]
  have hg := hr.gap hc hm hh hl (by omega) (by omega)
  obtain ⟨hx,r,h₁,hv⟩ := hv
  obtain ⟨hy,s,h₂',hw⟩ := hw
  refine pair_no hx hy hj h₁ h₂' ?_ ?_
  · rw [hv,hw,eq_neg_of_add_eq_zero_left hs]
    simp [derivative_mul]
    ring
  let d := L.coeff 0
  let T := X-C d
  have hT : L.comp T = X := by rw [hl.eq_X_add_C he,add_comp,X_comp,C_comp]; exact sub_add_cancel _ _
  have h₁' (z : K) : (X-C z).comp T = X-C (L.eval z) := by
    rw [sub_comp,X_comp,C_comp,hl.eq_X_add_C he,eval_add,eval_X,eval_C,map_add]
    unfold T d
    ring
  have gt := congrArg (· * T.natDegree) (show (((X-C a)*(X-C b))^5 - H*L^4).natDegree = 2 by omega)
  rw [← natDegree_comp,sub_comp,pow_comp,mul_comp,h₁',h₁',mul_comp,pow_comp,hT,
    show T.natDegree = 1 from natDegree_X_sub_C _,mul_one] at gt
  exact pair_shape hx hy gt

end J2.GD.Triples
