module

public import J2.ThreeEightyFour.AtlasExactRow
import J2.Local.Corrections

/-! # The two exact degrees and leading forms of the corrected norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem edge_degree (h : Layer 1 1 48 N 10 f) (hb : Bound (inward 0 1) N A) :
    (f.natDegree:ℤ) ≤ 38+A := by
  have ht := profile_top (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; decide) h.top.ne
  obtain ⟨m,hm,he⟩ := ht.realized
  rw [wt_axis] at he
  rw [← h.row,← show (m 1:ℤ) = (col _).natDegree from he]
  obtain ⟨hm,hw⟩ := mem_face_iff.mp hm
  have hl := hb m hm
  rw [wt_inward] at hl hw
  omega

structure NormRows (N : Plane K) (z v d : K) : Prop where
  total : ∃ e : K, e ≠ 0 ∧ Layer 0 1 48 N 20 (C e*twig z v^5)
  horizontal : ∃ l : K, l ≠ 0 ∧ Layer 1 1 48 N 10 (C l*normTen d)

theorem NormRows.bound (h : NormRows N z v d) : Bound (inward 0 1) N (-28) := by
  obtain ⟨_,_,ht⟩ := h.total
  exact ht.top.bound

theorem NormRows.along (h : NormRows N z v d) : Bound hor N (-38) := by
  obtain ⟨_,_,ht⟩ := h.horizontal
  exact ht.top.bound

variable [CharZero K]

theorem Frame.norm_rows (h : Frame R G S a b c z v w d J)
    (hb : Bound hor (fold a b c z w G ^ 2 - fold a b c z w R ^ 3) (-38)) :
    NormRows (fold a b c z w G ^ 2 - fold a b c z w R ^ 3) z v d := by
  have hj := leading_jac h.zn h.jn h.folded_jac
  obtain ⟨t,ht,hm⟩ := norm_source h.second hj (mul_ne_zero h.jn h.zn)
  obtain ⟨l,hl,hs⟩ := norm_spike h.first h.dn hm ht hb
  refine ⟨?_,l,hl,hs⟩
  let N := fold a b c z w G ^ 2 - fold a b c z w R ^ 3
  have hn : Top (inward 0 1) N (-28) := by
    have hu := h.norm_total hb
    refine ⟨hu,fun hz => ?_⟩
    have hh := edge_degree hs (hu.drop hz)
    rw [natDegree_C_mul hl,normTen_degree] at hh
    omega
  have hk : Layer 0 1 48 N 20 (col (face (inward 0 1) (-28) N)) := ⟨hn,rfl⟩
  obtain ⟨e,he,hu⟩ := total_line (border_fold h.edge a b c w) hk (norm_bound h.folded_jac)
  exact ⟨e,he,hu ▸ hk⟩

theorem Frame.normal (h : Frame R G S a b c z v w d J) :
    ∃ U V, Frame U V S a b c z v w d J ∧
      NormRows (fold a b c z w V ^ 2 - fold a b c z w U ^ 3) z v d := by
  obtain ⟨U,V,hu,hb⟩ := h.updated
  exact ⟨U,V,hu,hu.norm_rows hb⟩

end J2.ThreeEightyFour.Atlas
