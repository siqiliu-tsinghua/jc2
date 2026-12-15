module

public import J2.Poles.NestedSplit

/-! # Transport of inward splits under higher order shears -/

@[expose] public section
noncomputable section
namespace J2

open MvPolynomial

variable {K : Type*} [Field K] {P Q H : Plane K} {a b r s k i : ℕ}

/-- A translation strictly above the slope leaves the whole initial
form unchanged, including the scalar in its monic normalization. -/
theorem Bound.late_shift (h : Bound (inward a b) P (-((a:ℤ)*k))) (hi : a < i*b) (z : K) :
    Bound (inward a b) (J2.subst (x K) (shiftY i z) P) (-((a:ℤ)*k)) ∧
    front (J2.subst (x K) (shiftY i z) P) k a b = front P k a b := by
  let w := inward a b
  have hl : i*w 0 < w 1 := by
    unfold w
    rw [inward_zero,inward_one,mul_neg,neg_lt_neg_iff]
    exact_mod_cast hi
  have hy : face w (w 1) (shiftY i z) = y K := by
    rw [shiftY,map_add,(((bound_x K w).pow i).C_mul z).face_zero hl,add_zero]
    exact (isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same
  have hx : face w (w 0) (x K) = x K :=
    (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same
  refine ⟨h.subst (bound_x _ w) (bound_shiftY hl.le z),?_⟩
  rw [front,h.face_subst (bound_x _ w) (bound_shiftY hl.le z),hx,hy,subst_id]

theorem Tie.late_shift (h : Tie P Q r s k a b) (hi : a < i*b) (z : K) :
    Tie (J2.subst (x K) (shiftY i z) P) (J2.subst (x K) (shiftY i z) Q) r s k a b := by
  obtain ⟨hp,hp'⟩ := h.first.late_shift hi z
  obtain ⟨hq,hq'⟩ := h.second.late_shift hi z
  exact ⟨h.ap,h.bp,h.coprime,hp,hq,by rw [hp',hq']; exact h.wide⟩

theorem Split.late_shift (g : Split P Q H r s k a b) (h : Tie P Q r s k a b)
    (hi : a < i*b) (z : K) :
    Split (J2.subst (x K) (shiftY i z) P) (J2.subst (x K) (shiftY i z) Q) H r s k a b := by
  refine ⟨g.ne,g.hom,g.wide,g.height,?_⟩
  rw [(h.first.late_shift hi z).2,(h.second.late_shift hi z).2]
  exact g.powers

end J2
