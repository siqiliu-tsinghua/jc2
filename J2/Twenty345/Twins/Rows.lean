module

public import J2.Twenty345.Twins.Move

/-! # Reading the six complementary roots in the centred coordinate -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {H : Polynomial F}

theorem Six.centered (h : Six H 1 (-1)) :
    ∃ (P : Polynomial F) (r : F), P.natDegree ≤ 9 ∧ P.coeff 4 = 0 ∧ r ≠ 0 ∧
      derivative H*(X^10-1)-P*H = C r := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨U,V,r,hu,hv,he,hr,hc⟩ := h.clock
  have h₁ : (X-C (1:F))^5 = X^5-1 := by rw [map_one,sub_pow_char,one_pow]
  have h₂ : (X-C (-1:F))^5 = X^5+1 := by
    rw [map_neg,map_one,sub_neg_eq_add,add_pow_char,one_pow]
  rw [h₁,h₂,show (X^5-1)*(X^5+1) = (X^10-1 : Polynomial F) by ring] at hc
  refine ⟨_,r,?_,?_,hr,hc⟩
  · apply (natDegree_add_le ..).trans
    apply max_le
    · apply natDegree_mul_le.trans
      apply (Nat.add_le_add hu (natDegree_add_le ..)).trans
      simp
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add hv (natDegree_sub_le ..)).trans
    simp
  rw [mul_add,mul_sub,mul_one,mul_one,coeff_add,coeff_add,coeff_sub,coeff_mul_X_pow',
    coeff_mul_X_pow',he]
  norm_num

omit [CharP F 5] in
theorem coeff_row (P : Polynomial F) {r : F} (hm : H.Monic) (hd : H.natDegree = 6)
    (hc : derivative H*(X^10-1)-P*H = C r) (n : ℕ) :
    (if 10 ≤ n then (((n-10:ℕ):F)+1)*H.coeff (n-10+1) else 0) - (n+1:F)*H.coeff (n+1) -
    ((if 6 ≤ n then P.coeff (n-6) else 0) +
    (if 5 ≤ n then P.coeff (n-5)*H.coeff 5 else 0) +
    (if 4 ≤ n then P.coeff (n-4)*H.coeff 4 else 0) +
    (if 3 ≤ n then P.coeff (n-3)*H.coeff 3 else 0) +
    (if 2 ≤ n then P.coeff (n-2)*H.coeff 2 else 0) +
    (if 1 ≤ n then P.coeff (n-1)*H.coeff 1 else 0) + P.coeff n*H.coeff 0) =
    if n = 0 then r else 0 := by
  have ht : H.coeff 6 = 1 := hd ▸ hm.coeff_natDegree
  have hh := congrArg (fun p => coeff p n) hc
  rw [mul_sub,mul_one,coeff_sub,coeff_sub,coeff_mul_X_pow',coeff_derivative,
    coeff_derivative,coeff_C] at hh
  have hq := H.as_sum_range_C_mul_X_pow
  rw [hd] at hq
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,map_one,one_mul] at hq
  conv at hh => lhs; rhs; rw [hq]
  simp only [mul_add,← mul_assoc,coeff_add,coeff_mul_X_pow',coeff_mul_C,zero_add,zero_le,
    ↓reduceIte,Nat.sub_zero] at hh
  simpa only [add_comm,add_left_comm,add_assoc,mul_comm,add_mul,mul_add,eq_comm] using hh

end J2.Twenty345.Twins
