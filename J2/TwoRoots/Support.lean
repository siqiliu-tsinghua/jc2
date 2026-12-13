module

public import J2.TwoRoots.Return

/-! # The common corner persists through the affine change of variables -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {E m n e : ℕ} {F R U : Plane K}

structure Band (F : Plane K) (E m : ℕ) : Prop where
  high : Bound (dir 1 1) F E
  low : Bound (inward 4 3) F (-(4*(m:ℤ)))
  start : Starts F m

theorem Band.reverse (h : Band F E m) (hm : E = n+m) (hn : 3*n = m+e) :
    Bound (dir 1 1) (rev E F) E ∧ Bound (dir 3 (-1)) (rev E F) e ∧
      Top (axis 0) (rev E F) n := by
  have hp : Bound (dir 1 1) (rev E F) E := h.high.invert_level
  have hq : Bound (dir 3 (-1)) (rev E F) e := by
    have ht := h.high.reverse_slope h.low
    rw [show (3:ℤ)*1-4 = -1 by decide,show 3*(E:ℤ)+ -(4*(m:ℤ)) = e by omega] at ht
    exact ht
  refine ⟨hp,hq,top_of_mem (m := idx n m) ?_ ?_ (by rw [wt_axis,idx_left])⟩
  · intro d hd
    have h₁ := hp _ hd
    have h₂ := hq _ hd
    rw [wt_dir] at h₁ h₂
    rw [wt_axis]
    omega
  · rw [mem_support_iff,← entry,rev,h.high.reverse_edge (by omega : (n:ℤ)+m*1 = E),border_coeff]
    exact mem_support_iff.mp h.start.mem

namespace Coords

variable (s : Coords K)

def invX := C (-s.t)*y K
def invY := C s.a*(x K+C s.t*y K-C s.c)

theorem untilt (R : Plane K) : subst s.invX s.invY (s.tilt R) = R := by
  have hu : subst s.invX s.invY s.first = x K := by
    simp only [first,map_add,map_mul,subst_x,subst_y,subst_C,invX,invY,map_neg]
    linear_combination (x K+C s.t*y K-C s.c)*s.unit_C
  have hv : subst s.invX s.invY s.second = y K := by
    simp only [second,map_mul,subst_x,subst_C,invX,map_neg]
    linear_combination y K*s.unit_C
  rw [tilt,subst_subst,hu,hv,subst_id]

theorem first_bound (w : Weight) (a : ℤ) (hx : w 0 ≤ a) (hy : w 1 ≤ a) (ha : 0 ≤ a) :
    Bound w s.first a :=
  (((bound_x K w).mono hx).add (((bound_y K w).C_mul s.t).mono hy)).add ((bound_C _ _).mono ha)

theorem tilt_top (h : Top (axis 0) R n) : Top (axis 1) (s.tilt R) n := by
  have hp : Bound (axis 1) (s.tilt R) n :=
    h.bound.subst (s.first_bound _ _ (by decide) (by decide) (by decide))
      (((bound_x K _).C_mul (-s.a)).mono (by decide))
  have ht : s.tilt R ≠ 0 := by
    intro he
    exact h.nonzero (by rw [← s.untilt R,he,map_zero])
  obtain ⟨a,ha⟩ := top_exists (axis 1) ht
  have hv : Bound (axis 0) s.invY (axis 1 1) :=
    ((((bound_x K _).mono (by decide)).add (((bound_y K _).C_mul s.t).mono
      (by decide))).sub ((bound_C _ _).mono (by decide))).C_mul _
  have hb := ha.bound.subst (((bound_y K _).C_mul (-s.t)).mono (by decide)) hv
  change Bound _ (subst s.invX s.invY _) _ at hb
  rw [s.untilt] at hb
  rwa [← le_antisymm (ha.le hp) (h.le hb)]

theorem tilt_bounds (h : Band F E m) (hm : E = n+m) (hn : 3*n = m+e) :
    Bound (mixed 3 1) (s.tilt (rev E F)) e ∧ Top (axis 1) (s.tilt (rev E F)) n ∧
    Bound (dir 1 1) (s.tilt (rev E F)) E := by
  obtain ⟨hp,hq,ht⟩ := h.reverse hm hn
  refine ⟨hq.subst (s.first_bound _ _ (by decide) (by decide) (by decide)) ?_,
    s.tilt_top ht,hp.subst (s.first_bound _ _ (by decide) (by decide) (by decide)) ?_⟩
  · exact ((bound_x K _).C_mul (-s.a)).mono (by decide)
  · exact ((bound_x K _).C_mul (-s.a)).mono (by decide)

theorem degree (h : Band F E m) (hm : E = n+m) (hn : 3*n = m+e) :
    (border (s.finish e (s.tilt (rev E F)))).natDegree = n := by
  obtain ⟨hp,hq,ht⟩ := s.tilt_bounds h hm hn
  rw [finish,border_subst,hp.border_reindex,show border s.last = Polynomial.X by simp [last],
    Polynomial.comp_X]
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra hh
    obtain ⟨d,hd,hd'⟩ := profile_hit hh
    have hle := hq.bound _ (mem_face_iff.mp hd).1
    rw [wt_axis,hd'] at hle
    omega
  obtain ⟨d,hd,hd'⟩ := hq.realized
  have hh := ht _ hd
  have hl := hp _ hd
  rw [wt_axis] at hd'
  rw [wt_dir] at hh
  rw [wt_mixed] at hl
  have hv := profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by decide : mixed 3 1 0 ≠ 0) (mem_face_iff.mpr ⟨hd,show wt (mixed 3 1) d = (e:ℤ) by
      rw [wt_mixed]; omega⟩)
  rw [show d 1 = n by omega] at hv
  exact Polynomial.le_natDegree_of_ne_zero hv

end Coords
end J2.TwoRoots
