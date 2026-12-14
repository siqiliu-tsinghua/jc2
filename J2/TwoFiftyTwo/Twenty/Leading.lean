module

public import J2.TwoFiftyTwo.Twenty.Point

/-! # Transport to the calibrated sevenfold angle and its first two polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue
open TwoTwentyEight (line expandAt line_entry line_le line_coeff line_difference line_monomial)

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ} {M : Polynomial K} {m n u w c d : K}

theorem factor_weight (B : K) : Bound (inward 1 2) (factor B) (-7) := by
  rw [factor,denom,map_mul,map_pow (center B),map_pow (center B),center,map_sub,subst_y,subst_C,add_sub_cancel_right]
  exact (((nonpos _ 1 2).mul ((bound_y _ _).pow 7)).mono (by decide)).C_mul _

theorem factor_lines (hb : B ≠ 0) :
    line 7 0 (factor B) = X^7 ∧ line 7 1 (factor B) = C (2*B⁻¹)*X^8 := by
  have ht := factor_weight B
  have he : factor B = vertical (X^7*(C (B⁻¹^2)*(X+C B)^2)) := by
    rw [factor,denom,map_mul,map_pow (center B),map_pow (center B),center,map_sub,subst_y,subst_C,add_sub_cancel_right]
    simp only [map_mul,map_pow,map_add,vertical_C,vertical_X]
    ring
  rw [he] at ht ⊢
  rw [line_monomial (d := 7) ht,line_monomial (d := 7) ht,
    show 0+7 = 7+0 from rfl,add_comm 1,coeff_X_pow_mul,coeff_X_pow_mul,
    coeff_C_mul,coeff_C_mul,sq (X+C B),coeff_one_prod]
  have h₁ : B⁻¹^2*(B*B) = 1 := by field_simp
  have h₂ : B⁻¹^2*(B*1+B) = 2*B⁻¹ := by field_simp; ring
  simp only [coeff_zero_eq_eval_zero,eval_mul,eval_add,eval_X,eval_C,zero_add,
    coeff_add,coeff_X_one,coeff_C,ite_eq_right (by decide : (1:ℕ) ≠ 0),add_zero,h₁,h₂,map_one,one_mul,true_and]

theorem Point.high (h : Point P Q Z B δ J m n) :
    let A := line 14 0 P
    let a := line 14 1 P
    let T := line 21 0 Q
    let t := line 21 1 Q
    let F := line 14 0 Z
    let G := line 14 1 Z
    (A*F-X^7*T).natDegree ≤ 12 ∧
      (A*G+a*F-(X^7*t+C (2*B⁻¹)*X^8*T)).natDegree ≤ 13 := by
  have hs := factor_weight B
  have hd := line_difference (h.p.mul h.z) (hs.mul h.q) ((dvd_neg.mpr h.rel).trans
    (by rw [neg_sub]))
  have hp : expandAt 28 (P*Z) = expandAt 14 P*expandAt 14 Z := h.p.reindex_mul h.z _
  have hq : expandAt 28 (factor B*Q) = expandAt 7 (factor B)*expandAt 21 Q := hs.reindex_mul h.q _
  have h₀ := hd 0
  have h₁ := hd 1
  obtain ⟨hl,hn⟩ := factor_lines h.bn
  simp only [TwoTwentyEight.line,hp,hq,coeffX_zero,map_mul,first_product] at h₀ h₁ hl hn ⊢
  rw [hl] at h₀
  rw [hl,hn] at h₁
  exact ⟨h₀,h₁⟩

theorem Point.source_terms (h : Point P Q Z B δ J m n) :
    localJac 8 12 P Q =
      MvPolynomial.monomial (idx 17 0) (J*B)+MvPolynomial.monomial (idx 17 1) J+
        MvPolynomial.monomial (idx 18 0) (J*δ) := by
  simp [h.source,monomial_pair]
  ring

theorem Point.site (h : Point P Q Z B δ J m n) :
    TwoTwentyEight.Site (face (inward 1 2) (-14) P) (face (inward 1 2) (-21) Q)
      (face (inward 1 2) (-14) Z) m (J*B) := by
  refine ⟨h.mn,mul_ne_zero h.jn h.bn,bound_of_homogeneous (homogeneous_face _ _ _),
    bound_of_homogeneous (homogeneous_face _ _ _),bound_of_homogeneous (homogeneous_face _ _ _),
    (entry_face (by rw [wt_inward,idx_left,idx_right]; decide)).trans h.left,
    (entry_face (by rw [wt_inward,idx_left,idx_right]; decide)).trans h.right,?_,?_⟩
  · rw [← h.p.face_localJac h.q,h.source_terms,map_add,map_add,
      face_monomial,face_monomial,face_monomial]
    norm_num [wt_inward,monomial_pair]
  intro i j hi hj
  rw [entry_face (by rw [wt_inward,idx_left,idx_right]; omega),← h.p.face_mul h.z,
    entry_face (by rw [wt_inward,idx_left,idx_right]; omega)]
  have ht := coeff_eq_zero_of_natDegree_lt (h.high.1.trans_lt (by omega : 12 < j))
  rw [coeff_sub,← show line 28 0 (P*Z) = line 14 0 P*line 14 0 Z by
        simp only [TwoTwentyEight.line,coeffX_zero,show expandAt 28 (P*Z) = expandAt 14 P*expandAt 14 Z from
          h.p.reindex_mul h.z _,map_mul],coeff_X_pow_mul',ite_eq_left (by omega),
    line_entry (d := 28) (h.p.mul h.z) (k := i) (by omega),
    line_entry (d := 21) h.q (k := i) (by omega),sub_eq_zero] at ht
  exact ht.symm

end J2.TwoFiftyTwo.Twenty
