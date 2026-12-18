module

public import J2.Twenty345.Five.Cartier

/-! # Three coefficients at infinity read at intervals of five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem Long.fifth (h : Long G j 0 1) :
    ∃ Z U : Polynomial F, Z.natDegree ≤ 4 ∧ U.natDegree ≤ 4 ∧ U.coeff 4 = 7 ∧
      ∃ r : F, r ≠ 0 ∧
        derivative G*G^4*X^10 - derivative G*G^4*X^5 - G^5*Z*X^5 + G^5*U =
        C r*(X-1)^j*G^4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨U,V,r,hr,hU,hV,ht,hc⟩ := h.clock
  have hj := h.bound
  rw [map_zero,sub_zero,map_one] at hc
  refine ⟨U+V*(X-1)^j,U,(natDegree_add_le ..).trans
    (max_le hU (natDegree_mul_le.trans ?_)),hU,ht,r,hr,?_⟩
  · rw [natDegree_pow,show (X-1 : Polynomial F).natDegree = 1 by simpa using natDegree_X_sub_C (1:F)]
    omega
  have hw : (X-1)^(5-j)*(X-1)^j = (X^5-1 : Polynomial F) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega),sub_pow_char,one_pow]
  linear_combination (X-1)^j*G^4*hc - (X^5*derivative G-U*G)*G^4*hw

theorem Long.rows (h : Long G j 0 1) :
    ∃ a : F, ∀ k : ℕ, 3+j ≤ k →
      (↑k+1:F)*G.coeff (k+1)^5 - (↑(k+1:ℕ)+1:F)*G.coeff (k+2)^5 -
        G.coeff (k+1)^5*a+G.coeff (k+2)^5*7 = 0 := by
  obtain ⟨Z,U,hZ,hU,ht,r,hr,he⟩ := h.fifth
  refine ⟨Z.coeff 4,fun k hk => ?_⟩
  have hh : (C r*(X-1)^j*G^4).natDegree < (k+2)*5+4 := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_C_mul hr,natDegree_pow,show (X-1 : Polynomial F).natDegree = 1 by simpa using natDegree_X_sub_C (1:F),natDegree_pow,h.degree]
    omega
  have hp (P : F[X]) : (P*X^5).coeff ((k+2)*5+4) = P.coeff ((k+1)*5+4) := by
    rw [show (k+2)*5+4 = ((k+1)*5+4)+5 by omega,coeff_mul_X_pow]
  have hq (P : F[X]) : (P*X^10).coeff ((k+2)*5+4) = P.coeff (k*5+4) := by
    rw [show (k+2)*5+4 = (k*5+4)+10 by omega,coeff_mul_X_pow]
  have he' := congrArg (fun p => coeff p ((k+2)*5+4)) he
  rw [coeff_add,coeff_sub,coeff_sub,hq,hp,hp,cartier,cartier,fifth_product G hZ,
    fifth_product G hU,ht,coeff_eq_zero_of_natDegree_lt hh] at he'
  exact he'

theorem Long.leading (h : Long G j 0 1) :
    G.coeff (5+j) = 1-(j:F) ∧ 2*G.coeff (4+j) = (2-j)*(1-j:F) := by
  obtain ⟨a,hp⟩ := h.rows
  have h₁ := hp (5+j) (by omega)
  have h₂ := hp (4+j) (by omega)
  have h₃ := hp (3+j) le_rfl
  have ht := h.monic.coeff_natDegree
  rw [h.degree] at ht
  have hz := coeff_eq_zero_of_natDegree_lt (show G.natDegree < 7+j by rw [h.degree];omega)
  rw [show 5+j+1 = 6+j by omega,show 5+j+2 = 7+j by omega,ht,hz] at h₁
  rw [show 4+j+1 = 5+j by omega,show 4+j+2 = 6+j by omega,ht] at h₂
  rw [show 3+j+1 = 4+j by omega,show 3+j+2 = 5+j by omega] at h₃
  norm_num [Nat.cast_add] at h₁ h₂ h₃
  have ha : a = 1+j := by grind only
  have hh := h.bound
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  constructor
  · apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 5)
    rcases hj with rfl|rfl|rfl <;> norm_num at * <;> grind only
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 5)
  rcases hj with rfl|rfl|rfl <;> norm_num at * <;> grind only

end J2.Twenty345.Five
