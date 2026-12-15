module

public import J2.ElevenPlace.End
public import J2.Path.Apply
public import J2.Path.UniqueCenter

/-! # The two common translations at the extra horizontal place of degree 300 -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem sixteenth (g : Routed P Q H z 3 5 48 12 44 12 4 1 4 3 11 ⟨44,4,[]⟩) : False := by
  have w := g.centered.toNormal
  obtain ⟨T,hT⟩ := w.horizontal_data
  obtain ⟨U,V,f,W,J,h,_,_,hr,β,δ,_,hδ,rfl,rfl⟩ :=
    principal_with_scalars g.toBranch w rfl (n := 12) rfl (.inl (by decide))
  obtain ⟨t,ht,ho⟩ := principal_place g.toBranch w (by decide) h.top h.poly.origin hr
  have hs (a : K) (ha : a ≠ 0) : 2*(row T).rootMultiplicity a < 12 := by
    have hh := Cover.two_orders hT.ne ha
    rw [hT.order_zero g.centered,hT.degree] at hh
    change (row T).rootMultiplicity a + 44 ≤ 48 at hh
    omega
  have hu := g.leading_left.bound
  have hv := g.leading_right.bound
  rw [Nat.cast_one] at hu hv
  obtain ⟨S,hS⟩ := hT.switched_poly hs (by decide : 0 < 2) h.secondHeight h.other_top
    (hv.undo_center δ (z^4)) (hu.undo_center β (z^4))
  have hq := centerFace_column hv (by decide) (z^4)
  rw [g.degrees.right] at hq
  have hb := hq.C_mul δ
  refine ElevenPlace.lower h hS (le_antisymm ?_ (le_natDegree_of_ne_zero ?_)) ?_ ht ho
  · exact hb.slice_degree (by decide)
  · exact Bound.center_vertex (u := 4) (E := 20) hv (g.minimal.horizontal_right w.right).bound
      (mem_face_iff.mp w.right.mem).1 hδ (z^4) rfl
  · unfold CornerBound
    rw [wt_idx,dir_zero,dir_one]
    exact hb

end J2.ThreeHundred
