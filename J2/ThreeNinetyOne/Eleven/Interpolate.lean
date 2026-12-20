module

public import J2.ThreeNinetyOne.Eleven.Flip

/-! # The top three weight levels from the two local bounds -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

theorem arc_order {L : ℤ} (h : Top (dir 1 2) P L) (hl : 94 ≤ L)
    (hw : Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) 24) :
    24 ≤ (faceCol (dir 1 2) L P).rootMultiplicity a := by
  have hb := h.bound.subst (bound_x K _) (arc_bound a b c)
  have he : faceCol (dir 1 2) L (subst (x K) (arc a b c) P) =
      (faceCol (dir 1 2) L P).comp (X+C a) := by
    rw [faceCol,faceCol,← hb.border_reindex,← h.bound.border_reindex,flip_any h.bound]
    rw [arc_subst,border_center,border_shear _ (by decide),border_shear _ (by decide)]
  have hf : faceCol (dir 1 2) L (subst (x K) (arc a b c) P) ≠ 0 := by
    rw [he]
    intro hx
    have hs := congrArg (fun q : K[X] => q.comp (X-C a)) hx
    apply h.faceCol_ne (by decide)
    simpa only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,zero_comp] using hs
  have ho := congrArg (fun f : K[X] => f.rootMultiplicity 0) he
  change (faceCol _ _ _).rootMultiplicity 0 = ((faceCol _ _ _).comp _).rootMultiplicity 0 at ho
  rw [order_comp (h.faceCol_ne (by decide)) (by simp),eval_add,eval_X,eval_C,zero_add,
    row_order_zero] at ho
  obtain ⟨p,ht,hy⟩ := profile_hit (i := 1) (coeff_natTrailingDegree_ne_zero.mpr hf)
  obtain ⟨hp,hx⟩ := mem_face_iff.mp ht
  have := hw p hp
  have hi : p 1 = (faceCol (dir 1 2) L P).rootMultiplicity a := hy.trans ho
  rw [wt_dir,hi] at this hx
  omega

theorem arc_dvd {L : ℤ} (h : Top (dir 1 2) P L) (hl : 94 ≤ L) (ha : d ≠ a)
    (h₁ : Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) 24)
    (h₂ : Bound (dir 1 (-1)) (subst (x K) (arc d e s) P) 24) :
    (X-C a)^24 * (X-C d)^24 ∣ faceCol (dir 1 2) L P := by
  have hc := coprime_linear (z := a) (v := X-C d) (by simp [sub_ne_zero.mpr ha.symm])
  exact (hc.pow).mul_dvd ((pow_dvd_pow _ (arc_order h hl h₁)).trans
    (pow_rootMultiplicity_dvd _ _)) ((pow_dvd_pow _ (arc_order h hl h₂)).trans
    (pow_rootMultiplicity_dvd _ _))

theorem reverse_border (hp : Bound (dir 1 2) P 96) (hm : MonicY P 48) (ha : d ≠ a)
    (h₁ : Window P Q a b c) (h₂ : Window P Q d e s) :
    border (invert 2 48 P) = (X-C a)^24 * (X-C d)^24 := by
  have ht : MonicY (invert 2 48 P) 48 := hm.invert hp
  have he : border (invert 2 48 P) = faceCol (dir 1 2) 96 P := hp.border_reindex 1
  have hh : Top (dir 1 2) P 96 := ⟨hp,fun hz => ht.border_ne (by rw [he,faceCol,hz]; simp)⟩
  have hd := arc_dvd hh (by decide) ha h₁.1 h₂.1
  rw [← he] at hd
  have h := ((monic_X_sub_C a).pow 24).mul ((monic_X_sub_C d).pow 24)
  exact (eq_of_monic_of_dvd_of_natDegree_le h ht.border_monic hd (by
    rw [ht.border_degree,((monic_X_sub_C a).pow 24).natDegree_mul ((monic_X_sub_C d).pow 24)]
    simp))

theorem interpolate (hp : Bound (axis 1) P 47) (ha : d ≠ a)
    (h₁ : Bound (dir 1 (-1)) (subst (x K) (arc a b c) P) 24)
    (h₂ : Bound (dir 1 (-1)) (subst (x K) (arc d e s) P) 24) :
    Bound (dir 1 2) P 93 := by
  intro p hmem
  obtain ⟨L,h⟩ := top_exists (dir 1 2) (MvPolynomial.support_nonempty.mp ⟨p,hmem⟩)
  apply (h.bound _ hmem).trans
  by_contra! hh
  have hd := natDegree_le_of_dvd (arc_dvd h (by omega) ha h₁ h₂) (h.faceCol_ne (by decide))
  rw [((monic_X_sub_C a).pow 24).natDegree_mul ((monic_X_sub_C d).pow 24)] at hd
  simp at hd
  obtain ⟨k,hk,_,he⟩ := h.faceCol_term (by decide)
  have := hp _ hk
  rw [wt_axis] at this
  omega

end J2.ThreeNinetyOne.Eleven
