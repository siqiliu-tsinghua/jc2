module

public import J2.Poles.Reverse
public import J2.Transfer.Swap

/-! # Transport of outer faces and common translations under inversion -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {L A F a b : ℤ} {m n : ℕ}

theorem Bound.invert_twice (h : Bound (dir 1 L) P A) :
    reindex (dir 1 L) A 1 (reindex (dir 1 L) A 1 P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h _ hd
  rw [reindex_monomial,reindex_monomial,wt_dir,idx_left,idx_right,
    Int.toNat_of_nonneg (sub_nonneg.mpr hh),wt_dir,mul_one,mul_one]
  rw [show (A-(A-(↑(d 0)+↑(d 1)*L)+↑(d 1)*L)).toNat = d 0 by omega,idx_eta]

/-- Inversion across the integral slope L sends an inward face to the
exterior face at slope L-a/b, retaining the entire column. -/
theorem Bound.reverse_face (h : Bound (dir 1 L) P A)
    (ht : Top (inward a b) (reindex (dir 1 L) A 1 P) F) (hb : b ≠ 0) :
    Top (dir b (b*L-a)) P (b*A+F) ∧
      faceCol (dir b (b*L-a)) (b*A+F) P = faceCol (inward a b) F (reindex (dir 1 L) A 1 P) := by
  have hh := h.invert_level.reverse_slope ht.bound
  rw [h.invert_twice] at hh
  have he : reindex (inward a b) F 1 (reindex (dir 1 L) A 1 P) =
      reindex (dir b (b*L-a)) (b*A+F) 1 P := by
    rw [P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [reindex_monomial,reindex_monomial,reindex_monomial,wt_inward,idx_left,idx_right,
      Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_dir,wt_dir]
    ring_nf
  have hc := congrArg border he
  rw [ht.bound.border_reindex,hh.border_reindex] at hc
  refine ⟨⟨hh,?_⟩,hc.symm⟩
  intro hz
  apply ht.faceCol_ne (by simpa using hb)
  rw [faceCol,hc,hz,map_zero]

theorem Bound.reverse_shift (h : Bound (dir 1 L) P A) (he : (m:ℤ)+n = L) (z : K) :
    reindex (dir 1 L) A 1 (J2.subst (x K) (shiftY m z) P) =
      J2.subst (x K) (shiftY n z) (reindex (dir 1 L) A 1 P) := by
  have hx : x K = monomial (idx 1 0) 1 := by simp [monomial_pair]
  have hy : y K = monomial (idx 0 1) 1 := by simp [monomial_pair]
  have hp : x K^m = monomial (idx m 0) 1 := by simp [monomial_pair]
  have ht : reindex (dir 1 L) (dir 1 L 0) 1 (x K) = 1 := by
    rw [hx,reindex_term]
    simp [wt_idx]
  rw [h.reindex_subst (bound_x K _) (bound_shiftY (by simp; omega) z) ht,
    shiftY,map_add,reindex_C_mul,hy,hp,reindex_term,reindex_term]
  simp [wt_idx,shiftY,show (L-m).toNat = n by omega]

end J2
