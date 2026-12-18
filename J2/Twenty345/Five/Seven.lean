module

public import J2.Twenty345.Five.Divide

/-! # Excluding seven complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem read7 {a b : F} (h : Long G 1 0 1)
    (hg : G = X^7+(C a*X+C b)*(X-1)) :
    a*b+b^2 ≠ 0 ∧
    a^2+a*b = 0 ∧
    -2*b^2 = 0 ∧
    2*a*b+b^2 = 0 ∧
    -a^2+a*b+2*b = 0 ∧
    a+b = 0 ∧
    a+b = 0 := by
  obtain ⟨U,V,r,hr,_,_,_,hc⟩ := h.clock
  norm_num [map_zero,map_one] at hc
  let S := C (a*b+b^2)*X^0+
    C (a^2+a*b)*X^1+
    C (-2*b^2)*X^2+
    C (2*a*b+b^2)*X^3+
    C (-a^2+a*b+2*b)*X^4+
    C (a+b)*X^5+
    C (a+b)*X^6
  let P := 2*X^8+2*X^7+2*X^6+2*X^5+2*X^4+(C a-C b)*X^2+(C a+C b)*X+C a+C b
  have he : derivative G*(X^5*(X-1)^4)-P*G = S := by
    rw [hg]
    unfold P S
    simp only [map_add,map_neg,map_mul,map_pow,map_ofNat]
    have hh := division7 X (C a) (C b)
    norm_num [derivative_mul,derivative_pow,map_ofNat] at hh ⊢
    linear_combination hh
  have hd : G ∣ S-C r := by
    rw [← he,← hc]
    exact ⟨U*(X-1)^4+V*X^5-P,by ring⟩
  have hd' := h.degree
  have hh : S = C r := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hd
    apply (natDegree_sub_le ..).trans_lt
    rw [hd',natDegree_C]
    apply max_lt _ (by decide)
    unfold S
    repeat' first | apply (natDegree_add_le ..).trans_lt | apply max_lt |
      apply (natDegree_C_mul_X_pow_le ..).trans_lt | decide
  have hm (n : ℕ) := congrArg (fun A : Polynomial F => A.coeff n) hh
  simp only [S,coeff_add,coeff_C_mul_X_pow,coeff_C] at hm
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show a*b+b^2 = r by simpa using hm 0).trans_ne hr
  · simpa using hm 1
  · simpa using hm 2
  · simpa using hm 3
  · simpa using hm 4
  · simpa using hm 5
  · simpa using hm 6

theorem seven (h : Long G 1 0 1) {a b : F} (hg : G = X^7+(C a*X+C b)*(X-1)) :
    False := by
  obtain ⟨hn,_,_,_,_,ha,_⟩ := read7 h hg
  grind only

end J2.Twenty345.Five
