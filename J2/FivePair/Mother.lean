module

public import J2.GD.Triples.Factor

/-! # Factoring the clock with two fivefold points and two simple points -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A H L f g S : K[X]} {a b c r t v w : K}


def Relation (A H L : K[X]) (c : K) : Prop :=
  11*derivative A*H*L-A*derivative H*L-4*A*H*derivative L = C c

theorem relation (h : Clock 3 4 (A^5*H) (A*H*L) c) : Relation A H L c := by
  have he := h.eqn
  rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  unfold Relation
  apply mul_left_cancel₀ h.nz
  linear_combination he

theorem factor_clock [CharZero K] [IsAlgClosed K] (h : Clock 3 4 f S 1) (hf : f.Monic)
    (hd : f.natDegree = 12) (ht : t ≠ 0) (h₀ : f.rootMultiplicity 0 = 5)
    (h₁ : f.rootMultiplicity t = 5) (hs : ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1) :
    ∃ H L, H.Monic ∧ H.natDegree = 2 ∧ L.natDegree = 5 ∧
      f = (X*(X-C t))^5*H ∧ Relation (X*(X-C t)) H L 1 := by
  obtain ⟨H,hm,he,hr⟩ := Triples.split_uniform hf (xs := [0,t]) (n := 4)
    (by simp [ht.symm]) (by simp [h₀,h₁]) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hz
      exact hs z hz.1 hz.2)
  simp only [Triples.core,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    map_zero,sub_zero,mul_one] at he hr
  have ha := monic_X (R := K) |>.mul (monic_X_sub_C t)
  have hh' : (X*(X-C t)).natDegree = 2 := by
    rw [monic_X.natDegree_mul (monic_X_sub_C t),natDegree_X,natDegree_X_sub_C]
  have hh := hd
  rw [he,(ha.pow 5).natDegree_mul hm,natDegree_pow,hh'] at hh
  have hh'' : H.natDegree = 2 := by omega
  have hv := rad_dvd h.nz (L := S) fun z hz => (h.at_root hz).1
  rw [hr] at hv
  obtain ⟨L,hL⟩ := hv
  have hn := h.nonzero
  rw [hL] at hn
  have hd' : S.natDegree = 4+L.natDegree := by
    rw [hL,natDegree_mul (ha.mul hm).ne_zero (right_ne_zero_of_mul hn),
      ha.natDegree_mul hm,hh'',hh']
  have h₉ := h.degree (by omega) (by omega)
  refine ⟨H,L,hm,hh'',by omega,he,?_⟩
  rw [he,hL] at h
  exact relation h

theorem Relation.left_unit (h : Relation (X*(X-C t)) H L 1) : H.eval 0 ≠ 0 := by
  intro hz
  have he := congrArg (eval 0) h
  simp [hz] at he

def quadratic (r b : K) := 1+C (r-1-b)*X+C b*X^2

theorem normalized_quad (hd : H.natDegree = 2) (hw : H.eval 0 ≠ 0) (t : K) :
    H.comp (C t*X) = C (H.eval 0)*quadratic (H.eval t/H.eval 0) (H.coeff 2*t^2/H.eval 0) := by
  have hH : H = C (H.eval 0)+C (H.coeff 1)*X+C (H.coeff 2)*X^2 := by
    simpa [Finset.sum_range_succ,coeff_zero_eq_eval_zero] using
      H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have hv := congrArg (eval t) hH
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hv
  have he : H.eval t/H.eval 0-1-H.coeff 2*t^2/H.eval 0 = H.coeff 1*t/H.eval 0 := by
    field_simp
    linear_combination hv
  conv_lhs => rw [hH]
  rw [quadratic,he,add_comp,add_comp,mul_comp,mul_comp,C_comp,C_comp,C_comp,X_comp,pow_comp,X_comp]
  simp only [div_eq_mul_inv,map_mul,map_pow]
  have hi : C (H.eval 0) * C (H.eval 0)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hw,map_one]
  linear_combination -(C (H.coeff 1)*C t*X+C (H.coeff 2)*C t^2*X^2)*hi

theorem Relation.change (h : Relation (X*(X-C t)) H L 1)
    (hq : H.comp (C t*X) = C w*g) :
    Relation (X*(X-1)) g (C (-4*t*w)*L.comp (C t*X)) (-4) := by
  have he := congrArg (fun p : K[X] => p.comp (C t*X)) h
  have hd := congrArg derivative hq
  simp only [derivative_comp,derivative_C_mul,derivative_X,mul_one] at hd
  simp only [derivative_mul,derivative_X,derivative_X_sub_C,sub_comp,mul_comp,C_comp,hq,X_comp,
    add_comp,one_comp,ofNat_comp,map_one] at he
  norm_num at he
  unfold Relation
  rw [derivative_C_mul,derivative_comp]
  norm_num [map_ofNat,derivative_mul]
  linear_combination -4*he - 4*C t*(X*(X-1))*L.comp (C t*X)*hd

theorem Relation.normalize (h : Relation (X*(X-C t)) H L 1)
    (hd : H.natDegree = 2) (hl : L.natDegree = 5) :
    ∃ g : K[X], g.natDegree ≤ 5 ∧ Relation (X*(X-1))
      (quadratic (H.eval t/H.eval 0) (H.coeff 2*t^2/H.eval 0)) g (-4) := by
  refine ⟨_,?_,h.change (normalized_quad hd h.left_unit _)⟩
  refine (natDegree_C_mul_le ..).trans ?_
  rw [natDegree_comp,hl]
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le ..)).trans (by simp)

end J2.FivePair
