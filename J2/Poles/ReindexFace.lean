module

public import J2.Poles.OuterFacePole

/-! # Returning a second unshifted face to the original coordinates -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {w : Weight} {M n a b : ℤ}

/-- Following a vertex at zero in the outer chart is the same as
rotating to the combined weight in the original support. -/
theorem Bound.return_face (h : Bound w P M) (hx : w 0 ≠ 0) (hb : b ≠ 0)
    (ht : Top (inward a b) (reindex w M 1 P) n) :
    let v := dir (b*w 0) (b*w 1-a)
    Top v P (b*M+n) ∧ faceCol v (b*M+n) P =
      faceCol (inward a b) n (reindex w M 1 P) := by
  let v := dir (b*w 0) (b*w 1-a)
  have hw (d : Exponent) (hd : d ∈ P.support) :
      wt (inward a b) (idx (M-wt w d).toNat (d 1)) = wt v d-b*M := by
    unfold v
    rw [wt_dir,wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),
      wt_pair]
    ring
  have he : faceCol v (b*M+n) P = faceCol (inward a b) n (reindex w M 1 P) := by
    rw [faceCol,faceCol,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [reindex_monomial,face_monomial,hw _ hd,sub_eq_iff_eq_add']
    split
    · simp [monomial_pair]
    · rfl
  refine ⟨⟨?_,?_⟩,he⟩
  · intro d hd
    have ht' : idx (M-wt w d).toNat (d 1) ∈ (reindex w M 1 P).support := by
      apply mem_support_iff.mpr
      rw [P.as_sum,map_sum,coeff_sum,Finset.sum_eq_single_of_mem d hd]
      · rw [reindex_monomial,coeff_monomial,ite_eq_left rfl]
        exact mem_support_iff.mp hd
      intro t hu hne
      rw [reindex_monomial,coeff_monomial,ite_eq_right]
      intro hh
      obtain ⟨hl,hr⟩ := idx_eq_iff.mp hh
      have hm : wt w t = wt w d := by have := h d hd; have := h t hu; omega
      rw [wt_pair,wt_pair,hr,add_left_inj,mul_left_inj' hx] at hm
      exact hne (exp_ext (by exact_mod_cast hm) hr)
    have := ht.bound _ ht'
    rw [hw _ hd] at this
    exact sub_le_iff_le_add'.mp this
  intro hz
  apply ht.faceCol_ne (by rw [inward_zero]; omega)
  rw [← he,faceCol,hz,map_zero]

end J2
