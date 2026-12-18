module

public import J2.Twenty345.Twins.Rows

/-! # Scalar form of the clock and the two endpoint equations -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {H P : Polynomial F} {a b c d e f r : F} {p : ℕ → F}

structure Values (a b c d e f r : F) (p : ℕ → F) : Prop where
  gap : p 4 = 0
  nz : r ≠ 0
  plus : 2*(6+5*a+4*b+3*c+2*d+e)+(1+a+b+c+d+e+f) = 0
  minus : -2*(-6+5*a-4*b+3*c-2*d+e)+(1-a+b-c+d-e+f) = 0
  r15 : 6 - (p 9) = 0
  r14 : 5*a - (p 8+p 9*a) = 0
  r13 : 4*b - (p 7+p 8*a+p 9*b) = 0
  r12 : 3*c - (p 6+p 7*a+p 8*b+p 9*c) = 0
  r11 : 2*d - (p 5+p 6*a+p 7*b+p 8*c+p 9*d) = 0
  r10 : e - (p 4+p 5*a+p 6*b+p 7*c+p 8*d+p 9*e) = 0
  r9 : 0 - (p 3+p 4*a+p 5*b+p 6*c+p 7*d+p 8*e+p 9*f) = 0
  r8 : 0 - (p 2+p 3*a+p 4*b+p 5*c+p 6*d+p 7*e+p 8*f) = 0
  r7 : 0 - (p 1+p 2*a+p 3*b+p 4*c+p 5*d+p 6*e+p 7*f) = 0
  r6 : 0 - (p 0+p 1*a+p 2*b+p 3*c+p 4*d+p 5*e+p 6*f) = 0
  r5 : -6 - (p 0*a+p 1*b+p 2*c+p 3*d+p 4*e+p 5*f) = 0
  r4 : -5*a - (p 0*b+p 1*c+p 2*d+p 3*e+p 4*f) = 0
  r3 : -4*b - (p 0*c+p 1*d+p 2*e+p 3*f) = 0
  r2 : -3*c - (p 0*d+p 1*e+p 2*f) = 0
  r1 : -2*d - (p 0*e+p 1*f) = 0
  r0 : -e - (p 0*f) = r

theorem Six.values (h : Six H 1 (-1)) :
    ∃ r p, Values (H.coeff 5) (H.coeff 4) (H.coeff 3) (H.coeff 2) (H.coeff 1)
      (H.coeff 0) r p := by
  obtain ⟨P,r,hp,hg,hr,hc⟩ := h.centered
  have ht := h.monic.coeff_natDegree
  rw [h.degree] at ht
  have hf := H.as_sum_range_C_mul_X_pow
  rw [h.degree] at hf
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,map_one,one_mul] at hf
  have ha := h.left
  have hb := h.right
  rw [hf] at ha hb
  norm_num [derivative_mul,derivative_pow,eval_add,eval_mul,eval_pow,map_ofNat] at ha hb
  have hh (n : ℕ) (hn : 6 < n) : H.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hn)
  have hq (n : ℕ) (hn : 9 < n) : P.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn)
  have hrow := coeff_row P h.monic h.degree hc
  clear hf
  refine ⟨r,P.coeff,hg,hr,by linear_combination ha,by linear_combination hb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have he := hrow 15
    norm_num [ht,hh,hq] at he
    linear_combination he
  · have he := hrow 14
    norm_num [hh,hq] at he
    linear_combination he
  · have he := hrow 13
    norm_num [hh,hq] at he
    linear_combination he
  · have he := hrow 12
    norm_num [hh,hq] at he
    linear_combination he
  · have he := hrow 11
    norm_num [hh,hq] at he
    linear_combination he
  · have he := hrow 10
    norm_num [hh,hq] at he
    linear_combination he
  · have he := hrow 9
    norm_num [hh] at he
    linear_combination he
  · have he := hrow 8
    norm_num [hh] at he
    linear_combination he
  · have he := hrow 7
    norm_num [hh] at he
    linear_combination he
  · have he := hrow 6
    norm_num [hh] at he
    linear_combination he
  · have he := hrow 5
    norm_num [ht] at he
    linear_combination he
  · have he := hrow 4
    norm_num at he
    linear_combination he
  · have he := hrow 3
    norm_num at he
    linear_combination he
  · have he := hrow 2
    norm_num at he
    linear_combination he
  · have he := hrow 1
    norm_num at he
    linear_combination he
  · have he := hrow 0
    norm_num at he
    linear_combination he

end J2.Twenty345.Twins
