module

public import J2.Twenty345.Five.Seven

/-! # Excluding eight complementary sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem read8 {a b c : F} (h : Long G 2 0 1)
    (hg : G = X^8-X^7+C c*X^5+(C a*X+C b)*(X-1)^2) :
    2*c^2*b-2*a*b ≠ 0 ∧
    2*c^2*a-2*c^2*b-2*a^2-2*a*b+b^2 = 0 ∧
    -2*c^2*a-2*c^2*b+2*c*b-2*a^2+a*b-2*b^2 = 0 ∧
    -2*c^2*a+2*c^2*b+2*c*a+c*b+2*a*b+b^2 = 0 ∧
    2*c^2*a+c*a-a^2+a*b+2*b = 0 ∧
    2*c^3-2*c*a-c*b+a+b = 0 ∧
    2*c^3-2*c*a-c*b+a+b = 0 ∧
    -2*c*a-2*a+b = 0 := by
  obtain ⟨U,V,r,hr,_,_,_,hc⟩ := h.clock
  norm_num [map_zero,map_one] at hc
  let S := C (2*c^2*b-2*a*b)*X^0+
    C (2*c^2*a-2*c^2*b-2*a^2-2*a*b+b^2)*X^1+
    C (-2*c^2*a-2*c^2*b+2*c*b-2*a^2+a*b-2*b^2)*X^2+
    C (-2*c^2*a+2*c^2*b+2*c*a+c*b+2*a*b+b^2)*X^3+
    C (2*c^2*a+c*a-a^2+a*b+2*b)*X^4+
    C (2*c^3-2*c*a-c*b+a+b)*X^5+
    C (2*c^3-2*c*a-c*b+a+b)*X^6+
    C (-2*c*a-2*a+b)*X^7
  let P := -2*X^7+2*X^6+2*X^5+(2*C c-2)*X^4-2*C c*X^2+(-2*C c^2+C a-C b)*X-2*C c^2+2*C a
  have he : derivative G*(X^5*(X-1)^3)-P*G = S := by
    rw [hg]
    unfold P S
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    have hh := division8 X (C a) (C b) (C c)
    norm_num [derivative_mul,derivative_pow,map_ofNat] at hh ⊢
    linear_combination hh
  have hd : G ∣ S-C r := by
    rw [← he,← hc]
    exact ⟨U*(X-1)^3+V*X^5-P,by ring⟩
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show 2*c^2*b-2*a*b = r by simpa using hm 0).trans_ne hr
  · simpa using hm 1
  · simpa using hm 2
  · simpa using hm 3
  · simpa using hm 4
  · simpa using hm 5
  · simpa using hm 6
  · simpa using hm 7

theorem eight_rows {a b c : F} (hn : 2*c^2*b-2*a*b ≠ 0)
    (h₁ : 2*c^2*a-2*c^2*b-2*a^2-2*a*b+b^2 = 0)
    (h₄ : 2*c^2*a+c*a-a^2+a*b+2*b = 0) (h₆ : 2*c^3-2*c*a-c*b+a+b = 0)
    (h₇ : -2*c*a-2*a+b = 0) : False := by
  have ha : a ≠ 0 := by grind only
  have hb : b = (2*c+2)*a := by grind only
  subst b
  have h₃ : c^3 = (c^2+c+1)*a := by grind only
  have he : c^3-2*c^2 = (c^2+c+2)*a := by
    apply mul_left_cancel₀ ha
    grind only
  have hh : a = -2*c^2 := by grind only
  have hk : (2*c+1)*a = 1-2*c^2 := by
    apply mul_left_cancel₀ ha
    grind only
  grind only

theorem Long.false (h : Long G j z w) : False := by
  obtain ⟨H,hH⟩ := h.move
  rcases hH.sparse with ⟨rfl,a,b,he⟩|⟨rfl,a,b,c,he⟩
  · exact seven hH he
  obtain ⟨hn,h₁,_,_,h₄,_,h₆,h₇⟩ := read8 hH he
  exact eight_rows hn h₁ h₄ h₆ h₇

end J2.Twenty345.Five
