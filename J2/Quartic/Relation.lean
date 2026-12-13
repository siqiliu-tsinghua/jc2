module

public import J2.Quartic.Second

/-! # A necessary linear relation on the top polynomial alone -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B D H F I G L : Polynomial K} {J : K}

def combination (A T W V : Polynomial K) :=
  T*(2*A*derivative (derivative A)-(derivative A)^2) +
    W*(A*derivative A) + V*A^2

def Relation (A : Polynomial K) : Prop :=
  ∃ T W V : Polynomial K, T.natDegree ≤ 2 ∧ W.natDegree ≤ 2 ∧ V.natDegree ≤ 1 ∧
    (W.coeff 2 ≠ 0 ∨ V.coeff 1 ≠ 0) ∧ (combination A T W V).natDegree ≤ 8

theorem System.relation (h : System A B D H F I G L J) : Relation A := by
  obtain ⟨S,k,hs,hd,hh⟩ := h.first_form
  let u := (derivative S).coeff 0
  have hu : derivative S = C u := eq_C_of_natDegree_eq_zero (by rw [natDegree_derivative]; omega)
  have hm := force_degree h.l h.j u
  have hl : (F-seed A S u).natDegree ≤ 8 :=
    (natDegree_sub_le _ _).trans (max_le h.fdeg (seed_degree h.a hs _))
  obtain ⟨Z,b,hz,he⟩ := h.second_form hl hm (h.reduced u hu hd hh)
  let T := (48*C J)*S^2
  let W := 12*Z-(48*C J*C u)*S
  let V := 8*(force J L u-derivative Z)
  have hw : ((48*C J*C u)*S).natDegree ≤ 1 := by
    have h₁ := natDegree_mul_le (p := 48) (q := C J)
    have h₂ := natDegree_mul_le (p := 48*C J) (q := C u)
    refine natDegree_mul_le.trans ?_
    norm_num at h₁ h₂
    omega
  refine ⟨T,W,V,?_,?_,?_,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    have h₁ := natDegree_mul_le (p := 48) (q := C J)
    norm_num [natDegree_pow] at h₁ ⊢
    omega
  · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by omega))
    norm_num
    exact hz
  · refine natDegree_mul_le.trans ?_
    norm_num
    exact (natDegree_sub_le _ _).trans (max_le hm.le (by rw [natDegree_derivative]; omega))
  · by_cases hW : W.coeff 2 ≠ 0
    · exact .inl hW
    right
    have he' : (force J L u).coeff 1 ≠ 0 := by
      rw [← hm,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
        (show 0 < (force J L u).natDegree by omega))
    have ht := not_not.mp hW
    unfold W at ht
    rw [coeff_sub,coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt
      (show ((48*C J*C u)*S).natDegree < 2 by omega),sub_zero] at ht
    have ht' := (mul_eq_zero.mp ht).resolve_left (by norm_num)
    unfold V
    rw [coeff_ofNat_mul,coeff_sub,coeff_derivative,show 1+1 = (2:ℕ) by decide,ht',
      zero_mul,sub_zero]
    exact mul_ne_zero (by norm_num) he'
  · have hi : combination A T W V = 3*C J*disc A D F+4*C b*C J*A := by
      rw [hu] at hd
      unfold T W V
      rw [combination,disc,hd]
      unfold seed at he
      linear_combination 4*A*he
    rw [hi]
    apply natDegree_add_le_of_degree_le
    · rw [mul_assoc]
      refine natDegree_mul_le.trans ?_
      norm_num [natDegree_C_mul h.j]
      exact h.disc_bound
    · rw [mul_assoc,mul_assoc]
      refine natDegree_mul_le.trans ?_
      norm_num
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_C_mul h.j,h.a])

end J2.Quartic
