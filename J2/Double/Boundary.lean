module

public import J2.Double.Principal

/-!
# Equality at the extreme horizontal coefficient

When the degree of the highest coefficient is the exterior degree,
the polynomial residue has degree at most D. Equality forces a unique
pole of full order at every positive slope above that vertex.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double.Principal

variable {K : Type*} [Field K] {P Q : Plane K} {D c B k n l : ℕ} {J : K}
  {f W : Polynomial K} {w : Weight}

section
variable (h : Principal D c B k n P Q f W J)
include h

theorem pos : 0 < 2*B := by
  obtain ⟨a,_,ha⟩ := h.simple
  have := (order_le_degree f a).trans_eq h.deg
  omega

theorem vertex : idx n (2*B) ∈ P.support := by
  apply mem_support_iff.mpr
  change entry P n (2*B) ≠ 0
  rw [← slice_coeff,← h.top,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h.poly.nonzero

theorem origin : idx 0 (2*B) ∈ P.support := by
  have hh := h.poly.origin
  rw [slice_border,border_coeff] at hh
  exact mem_support_iff.mpr (hh.trans_ne one_ne_zero)

theorem shear (hl : 0 < l) (z : K) :
    Principal D c B k n (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) f W J := by
  have he : shiftY l z = moveY (-(Polynomial.C z*Polynomial.X^l)) := by simp [shiftY,moveY]
  refine ⟨⟨h.monic,h.deg,h.root,h.simple,?_,?_,h.jn,?_,h.dp,h.bound⟩,
    by rw [he]; exact h.poly.move h.pos _,by rw [he,h.poly.height.slice_moveY,h.top],
    h.secondHeight.subst (bound_x _ _) (bound_shiftY (by simp [axis]) _)⟩
  · rw [border_subst,h.first]; simp [shiftY,hl.ne']
  · rw [border_subst,h.second]; simp [shiftY,hl.ne']
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

end

variable [CharZero K] [IsAlgClosed K]
variable (h : Principal D c B k (2*D) P Q f W J)
include h

theorem pole (hn : W ≠ 0) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P (2*D) (2*B)) :
    ∃ z : K, ∃ m : ℕ, 0 < m ∧ m ≤ 2*B ∧
      (faceCol w (wt w (idx (2*D) (2*B))) P).rootMultiplicity z = m ∧
      (↑(2*B:ℕ):ℤ)*w 1 ≤ (w 1+w 0*((D:ℤ)-W.natDegree))*m := by
  have hw : dir (w 0) (w 1) = w := by funext t; fin_cases t <;> rfl
  obtain ⟨z,m,hm,hle,hz,he⟩ := h.poly.direction h.pos
    (a := w 0) (b := w 1) (r := wt w (idx (2*D) (2*B))) (by rwa [hw]) hx
    (by rw [h.top,wt_idx]) hn h.source (by have := h.bound; omega)
    (by rw [wt_idx]; nlinarith) (by
      rw [wt_idx]
      have := mul_nonneg (mul_nonneg hx.le (Int.natCast_nonneg c)) (Int.natCast_nonneg (2*B))
      linear_combination this)
  rw [hw] at hz
  rw [wt_idx] at he
  refine ⟨z,m,hm,hle,hz,?_⟩
  push_cast at he ⊢
  linear_combination he

theorem degree (hx : 0 < w 0) (hy : 0 < w 1) (hp : CornerBound w P (2*D) (2*B)) :
    W.natDegree ≤ D := by
  by_contra! hh
  have hn : W ≠ 0 := by intro he; rw [he,Polynomial.natDegree_zero] at hh; omega
  obtain ⟨_,m,hm,hle,_,ht⟩ := h.pole hn hx hy hp
  have h₁ := mul_lt_mul_of_pos_left (show (D:ℤ)-W.natDegree < 0 by omega) hx
  have h₂ := mul_lt_mul_of_pos_right h₁ (Int.natCast_pos.mpr hm)
  have h₃ := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) hy.le
  apply lt_irrefl (0:ℤ)
  linear_combination ht + h₂ + h₃

theorem pure (hn : W ≠ 0) (hd : W.natDegree = D) (hx : 0 < w 0) (hy : 0 < w 1)
    (hp : CornerBound w P (2*D) (2*B)) : ∃ z : K, PureCorner w P (2*D) (2*B) z := by
  obtain ⟨z,m,_,hle,hz,he⟩ := h.pole hn hx hy hp
  rw [hd,sub_self,mul_zero,add_zero,mul_comm (w 1)] at he
  have hm := le_antisymm hle (Int.ofNat_le.mp (le_of_mul_le_mul_right he hy))
  have ht := top_of_mem hp h.vertex rfl
  have hf : (faceCol w (wt w (idx (2*D) (2*B))) P).natDegree = 2*B := by
    have hl := ht.faceCol_order hx.ne' h.vertex rfl
    rw [idx_right] at hl
    obtain ⟨d,hD,_,hY⟩ := ht.faceCol_term hx.ne'
    have hh := h.poly.height d hD
    rw [wt_axis,hY] at hh
    omega
  exact ⟨z,full_multiplicity (ht.faceCol_ne hx.ne') hf (hz.trans hm)⟩

theorem lower (hn : W ≠ 0) (hd : W.natDegree = D)
    (hp : CornerBound (dir 1 l) P (2*D) (2*B)) :
    ∃ U V, Principal D c B k (2*D) U V f W J ∧ Bound (axis 0) U (↑(2*D:ℕ)) := by
  induction l generalizing P Q with
  | zero =>
    have hw : dir 1 (↑(0:ℕ)) = axis 0 := by funext t; fin_cases t <;> rfl
    exact ⟨P,Q,h,by unfold CornerBound at hp; rw [hw] at hp; simpa using hp⟩
  | succ l ih =>
    obtain ⟨z,hz⟩ := h.pure hn hd (by simp) (by simp) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := l+1) (by simp)
    have hh := h.shear (by omega : 0 < l+1) z
    refine ih hh (advance_corner hb hm h.pos (by simp) (by simp) (by simp) ?_)
    intro u t hu ht h₁
    refine hh.pure hn hd ?_ ?_ h₁
    · simp only [blend,dir_zero,mul_one]; omega
    · simp only [blend,dir_one]
      exact add_pos_of_pos_of_nonneg (mul_pos hu (by omega)) (mul_nonneg ht.le (by omega))

end J2.Double.Principal
