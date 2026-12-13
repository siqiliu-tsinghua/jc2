module

public import J2.HundredEight.Input

/-! # The boundary coefficient forces a single centre up to the vertical side -/

@[expose] public section
noncomputable section
namespace J2.HundredEight

open Residue NinetyNine
variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {l : ℕ}
  {J : K} {f W : Polynomial K}

namespace Pair
variable (h : Pair 8 P Q f W J)
include h

theorem firstVertex : idx 0 18 ∈ P.support := by
  have ht := h.poly.origin
  rw [slice_border,border_coeff] at ht
  exact MvPolynomial.mem_support_iff.mpr (ht.trans_ne one_ne_zero)

theorem vertex : idx 6 18 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  change entry P 6 18 ≠ 0
  rw [← slice_coeff,← h.top,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.poly.nonzero

open MvPolynomial in
theorem shear (hl : 0 < l) (z : K) :
    Pair 8 (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f W J := by
  have he : shiftY l z = moveY (-(Polynomial.C z*Polynomial.X^l)) := by simp [shiftY,moveY]
  refine ⟨by rw [he]; exact h.poly.move (by decide) _,
    by rw [he,h.poly.height.slice_moveY,h.top],h.secondHeight.subst (bound_x _ _)
      (bound_shiftY (by simp [axis]) _),h.monic,h.deg,h.root,?_,?_,h.jn,?_⟩
  · rw [border_subst,h.first]; simp [shiftY,hl.ne']
  · rw [border_subst,h.second]; simp [shiftY,hl.ne']
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

variable [CharZero K] [IsAlgClosed K]

theorem pure (hn : W ≠ 0) (hd : W.natDegree = 3) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P 6 18) : ∃ z : K, PureCorner w P 6 18 z := by
  have ht := top_of_mem hp h.vertex rfl
  have hw : dir (w 0) (w 1) = w := by funext t; fin_cases t <;> rfl
  obtain ⟨z,k,hk,hle,hz,he⟩ := h.poly.direction (by decide)
    (a := w 0) (b := w 1) (r := wt w (idx 6 18)) (by rwa [hw]) hx
    (by rw [h.top,wt_idx]) hn h.source (by decide)
    (by rw [wt_idx]; omega) (by rw [wt_idx]; omega)
  rw [hw] at hz
  rw [hd,wt_idx] at he
  norm_num at he
  have hm : k = 18 := by
    have : (18:ℤ) ≤ k := le_of_mul_le_mul_left (by rw [mul_comm]; linear_combination he) hy
    omega
  have hf : (faceCol w (wt w (idx 6 18)) P).natDegree = 18 := by
    have hl := ht.faceCol_order hx.ne' h.vertex rfl
    rw [idx_right] at hl
    obtain ⟨d,hD,_,hY⟩ := ht.faceCol_term hx.ne'
    have hh := h.poly.height d hD
    rw [wt_axis,hY] at hh
    omega
  exact ⟨z,full_multiplicity (ht.faceCol_ne hx.ne') hf (hz.trans hm)⟩

theorem lower (hn : W ≠ 0) (hd : W.natDegree = 3)
    (hp : CornerBound (dir 1 l) P 6 18) :
    ∃ U V, Pair 8 U V f W J ∧ Bound (axis 0) U 6 := by
  induction l generalizing P Q with
  | zero =>
    have hw : dir 1 (↑(0:ℕ)) = axis 0 := by funext t; fin_cases t <;> rfl
    exact ⟨P,Q,h,by unfold CornerBound at hp; rw [hw] at hp; simpa using hp⟩
  | succ l ih =>
    obtain ⟨z,hz⟩ := h.pure hn hd (by simp) (by simp) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    refine ih hh (advance_corner hb hm (by decide) (by simp) (by simp) (by simp) ?_)
    intro u t hu ht h₁
    refine hh.pure hn hd ?_ ?_ h₁
    · simp only [blend,dir_zero,mul_one]; omega
    · simp only [blend,dir_one]
      exact add_pos_of_pos_of_nonneg (mul_pos hu (by omega)) (mul_nonneg ht.le (by omega))

theorem support (hp : Bound (dir 1 4) P 78) :
    ∃ U V R, Cluster 8 U V R f J ∧ Bound (axis 1) U 18 ∧ Bound (axis 1) V 27 ∧
      Bound (axis 0) U 6 ∧ Bound (axis 0) V 9 := by
  obtain ⟨hn,hd⟩ := h.three hp
  obtain ⟨U,V,h',hu⟩ := h.lower hn hd (l := 4) (by norm_num [CornerBound,wt_idx]; exact hp)
  have hw : Bound (dir 1 4) U 78 := by
    intro d hd
    have h₁ := hu d hd
    have h₂ := h'.poly.height d hd
    rw [wt_axis] at h₁ h₂
    rw [wt_dir]; omega
  obtain ⟨R,hR,_⟩ := h'.cluster hw
  exact ⟨U,V,R,hR,h'.poly.height,h'.secondHeight,hu,hR.outer.1.right (by decide) (by decide)
    h'.firstVertex (by decide) hu h'.poly.height⟩

end Pair
end J2.HundredEight
