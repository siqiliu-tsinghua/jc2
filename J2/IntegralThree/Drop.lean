module

public import J2.IntegralThree.Resonance

/-! # The first variation of the cubic has degree at most five -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K]
    {f g φ A B F G H I M N T : Polynomial K} {j h s u v w a b c d : K}

/-- A constant third response has no quadratic term in its Cramer solution. -/
theorem constant (r : Layout 3 s u j 0 w a b c d A B H M) : a = 0 := by
  by_contra hn
  have ha : A.natDegree = 9 := r.degA
  have ha' := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hd : (squareTerm a b c).natDegree = 2 := by
    rw [squareTerm,add_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul hn,
      natDegree_X_pow]
    rw [natDegree_C_mul hn,natDegree_X_pow]
    exact lt_of_le_of_lt (by compute_degree! : (C b*X+C c).natDegree ≤ 1) (by decide)
  have hh := br_degree (i := 3) (l := 4) ha'
    (ne_zero_of_natDegree_gt (show 0 < (squareTerm a b c).natDegree by omega)) (by omega)
  have ht : (triple 3 1 s u (flow 3 3 s u A) H M).natDegree < 9 :=
    triple_low s u (flow_drop s u r.degA.le (by decide)) r.degH r.degM
  have he : br 3 4 A (squareTerm a b c) =
      3*A*C w-C d-4*triple 3 1 s u (flow 3 3 s u A) H M := by
    have hv := r.response
    rw [linearTerm,map_zero,zero_mul,zero_add] at hv
    linear_combination hv
  rw [he] at hh
  have hx : (3*A*C w-C d-4*triple 3 1 s u (flow 3 3 s u A) H M).natDegree ≤ 9 := by
    compute_degree!
    exact ⟨ha.le,ht.le⟩
  omega

theorem centered (r : Layout 3 s u j 0 w a b c d A B H M)
    (ha : A.Monic) (hb : B.Monic) (hz : A.coeff 8 = 0) :
    (flow 3 3 s u A).natDegree ≤ 5 := by
  have ha' := constant r
  subst a
  obtain ⟨hj,ht⟩ := r.angle_jet ha hb
  obtain ⟨φ,hφ⟩ := jet_exists 1 20 (by decide : 0 < 3) hj.base
  have he := hφ.congr.symm
  rw [pow_one] at he
  have hr : Reduced 3 s u 0 b c (reflect 9 A) (reflect 12 B) φ := by
    refine ⟨⟨natDegree_reflect_le.trans (max_le le_rfl r.degA.le),
      natDegree_reflect_le.trans (max_le le_rfl r.degB.le),
      by rw [coeff_zero_eq_eval_zero,hφ.value],?_,he,?_,not_power r.jn ht hj.base⟩,
      ?_,r.equation hz hφ.value (he.lower (by decide))⟩
    · have h₁ := hφ.first_coeff (by decide)
      rw [coeff_reflect,revAt_le (by decide),hz,mul_zero,Nat.cast_ofNat] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
    · have h₄ : Jet 4 3 20 (reflect 9 A) (φ^4) := by
        refine ⟨by decide,hj.base,by rw [eval_pow,hφ.value,one_pow],?_⟩
        rw [← pow_mul,Nat.mul_comm 4 3,pow_mul]
        exact he.symm.pow 4
      exact Agree.of_coeff (hj.unique h₄)
    have hn := r.nonzero
    tauto
  obtain ⟨rfl,h₂,h₃⟩ := simple hr hj
  have h7 : A.coeff 7 = 0 := by
    have hh := hr.cube.coeff (by decide : 2 < 7*3-1)
    rw [coeff_reflect,revAt_le (by decide)] at hh
    norm_num [pow_succ,convolution,Finset.sum_range_succ,hr.base,hr.center,h₂] at hh
    exact hh
  have h6 : A.coeff 6 = 0 := by
    have hh := hr.cube.coeff (by decide : 3 < 7*3-1)
    rw [coeff_reflect,revAt_le (by decide)] at hh
    norm_num [pow_succ,convolution,Finset.sum_range_succ,hr.base,hr.center,h₂,h₃] at hh
    exact hh
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he' : n < 9
  · interval_cases n <;> simp [coeff_flow,hz,h7,h6]
  exact coeff_eq_zero_of_natDegree_lt ((flow_drop s 0 r.degA.le (by decide)).trans_le
    (show 3*3 ≤ n by omega))

theorem drop (r : Layout 3 s u j 0 w a b c d A B H M) :
    (flow 3 3 s u A).natDegree ≤ 5 := by
  obtain ⟨z,hz⟩ := kill_next (n := 8) r.degA
  have ha : taylor z A ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor z A).natDegree by rw [natDegree_taylor,r.degA]; decide)
  have hb : taylor z B ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (taylor z B).natDegree by rw [natDegree_taylor,r.degB]; decide)
  have ht := inv_ne_zero (leadingCoeff_ne_zero.mpr ha)
  have hl := (r.shift z).scale ht (inv_ne_zero (leadingCoeff_ne_zero.mpr hb))
  have hd := centered hl (by rw [mul_comm]; exact GD.unit_monic ha)
    (by rw [mul_comm]; exact GD.unit_monic hb) (by rw [coeff_C_mul,hz,mul_zero])
  rw [scale_flow,natDegree_C_mul ht] at hd
  have he := shift_flow z s u 3 3 A
  change taylor z _ = flow 3 3 s (u+z*s) (taylor z A) at he
  rwa [← he,natDegree_taylor] at hd

end J2.IntegralThree
