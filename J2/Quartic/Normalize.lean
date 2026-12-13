module

public import J2.Quartic.Relation

/-! # Monic top coefficients and a depressed polynomial of degree eight -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B D H F I G L : Polynomial K} {J : K}

structure Terminal (A B : Polynomial K) (J : K) : Prop where
  a : A.natDegree = 8
  b : B.natDegree = 12
  am : A.Monic
  bm : B.Monic
  depressed : A.coeff 7 = 0
  j : J ≠ 0
  top : 2*A*derivative B-3*derivative A*B = C J

theorem Relation.mul (h : Relation A) (a : K) : Relation (A*C a) := by
  obtain ⟨T,W,V,ht,hw,hv,he,hl⟩ := h
  refine ⟨T,W,V,ht,hw,hv,he,?_⟩
  have hi : combination (A*C a) T W V = C (a^2)*combination A T W V := by
    norm_num [combination,derivative_mul]; ring
  rw [hi]
  exact (natDegree_C_mul_le _ _).trans hl

theorem Relation.shift (h : Relation A) (a : K) : Relation (A.comp (X+C a)) := by
  obtain ⟨T,W,V,ht,hw,hv,he,hl⟩ := h
  let f := X+C a
  have hf : f.natDegree = 1 := natDegree_X_add_C a
  have hh : ∀ p : Polynomial K, (p.comp f).natDegree = p.natDegree :=
    fun p => by rw [natDegree_comp,hf,mul_one]
  refine ⟨T.comp f,W.comp f,V.comp f,by rwa [hh],by rwa [hh],by rwa [hh],?_,?_⟩
  · have ne : ∀ (p : Polynomial K) (n : ℕ), 0 < n → p.natDegree ≤ n → p.coeff n ≠ 0 →
        (p.comp f).coeff n ≠ 0 := by
      intro p n hn hd hc
      have hd' := (hh p).trans (natDegree_eq_of_le_of_coeff_ne_zero hd hc)
      rw [← hd',coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hn.trans_eq hd'.symm))
    exact he.imp (ne W 2 (by decide) hw) (ne V 1 (by decide) hv)
  · have hi : combination (A.comp f) (T.comp f) (W.comp f) (V.comp f) =
        (combination A T W V).comp f := by
      norm_num [combination,f,derivative_comp,add_comp,mul_comp,sub_comp,pow_comp]
    rw [hi,hh]
    exact hl

variable [CharZero K]

theorem depress (ha : A.natDegree = 8) (hm : A.Monic) :
    ∃ u : K, (A.comp (X+C u)).coeff 7 = 0 := by
  refine ⟨-A.coeff 7 / 8,?_⟩
  have hc : A.coeff 8 = 1 := by rw [← ha,coeff_natDegree,hm.leadingCoeff]
  conv_lhs => arg 1; arg 1; rw [A.as_sum_range_C_mul_X_pow,ha]
  norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_add,coeff_C_mul,
    coeff_X,coeff_X_add_C_pow,Nat.choose,hc]

theorem System.normalize (h : System A B D H F I G L J) :
    ∃ U V : Polynomial K, ∃ j : K, Terminal U V j ∧ Relation U := by
  have an := ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.a]; decide)
  have bn := ne_zero_of_natDegree_gt (show 0 < B.natDegree by rw [h.b]; decide)
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have na : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr an)
  have nb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr bn)
  have am : (A*C a).Monic := monic_mul_leadingCoeff_inv an
  have bm : (B*C b).Monic := monic_mul_leadingCoeff_inv bn
  have ad : (A*C a).natDegree = 8 := by rw [mul_comm,natDegree_C_mul na,h.a]
  have bd : (B*C b).natDegree = 12 := by rw [mul_comm,natDegree_C_mul nb,h.b]
  obtain ⟨u,hu⟩ := depress ad am
  have nu : (X+C u).natDegree ≠ 0 := by simp
  refine ⟨_,_,a*b*J,⟨?_,?_,am.comp (monic_X_add_C u) nu,bm.comp (monic_X_add_C u) nu,
    hu,mul_ne_zero (mul_ne_zero na nb) h.j,?_⟩,(h.relation.mul a).shift u⟩
  · rw [natDegree_comp,natDegree_X_add_C,ad]
  · rw [natDegree_comp,natDegree_X_add_C,bd]
  · have he := congrArg (fun p => p.comp (X+C u)) h.top
    norm_num [derivative_comp,derivative_mul,mul_comp,sub_comp] at he ⊢
    linear_combination C a*C b*he

end J2.Quartic
