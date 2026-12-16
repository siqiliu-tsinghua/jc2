module

public import J2.SixPair.Input
public import J2.Poles.SmallSector

/-! # From the surviving coefficient to a diagonal with at most two roots -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem Frame.outer (h : Frame γ P Q R f J) :
    Guides P 14 Q 21 21 ∧ OuterOrders P 28 14 := by
  have := h.zero
  exact h.outer_orders (z := 0) (by decide) (by decide) (by decide) (by omega) (by omega)

theorem Frame.companion (h : Frame γ P Q R f J)
    (hk : 0 < k) (hu : k ≤ 2) (hp : Level (dir k 1) P 28) :
    Level (dir k 1) Q 42 := by
  apply h.outer.1.double (E := 14) (F := 21) (by decide) h.outer.2.vertex _ hk hu hp
  intro he
  exact pow_ne_zero 3 h.monic.ne_zero (by rw [← h.second,he,map_zero])

theorem Frame.order_cap (h : Frame 1 P Q R f J)
    (ho : (faceCol (dir 1 1) 28 P).rootMultiplicity 0 = 14) :
    Bound (axis 0) P 14 ∧ Bound (axis 0) Q 21 := by
  obtain ⟨hg,hw⟩ := h.outer
  have hb := hw.cap_one rfl h.table.first ho
  exact ⟨hb,hg.right (by decide) (by decide) hw.vertex (by decide) hb h.table.monic.bound⟩

theorem Frame.diagonal (h : Frame 8 P Q R f J) :
    ∃ U V W a, Frame 1 U V W f J ∧ Data.DoubleSide U 28 14 a := by
  let A : Plane K → Prop := fun U => ∃ V W, Frame 8 U V W f J
  have := h.zero
  have hw : ∀ ⦃U⦄, A U → OuterWitness U 28 14 8 := by
    rintro U ⟨V,W,g⟩
    exact g.witness (z := 0) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) g.seventh
  obtain ⟨U,⟨V,W,g⟩,hp⟩ := OuterWitness.lower (m := 28) (E := 14)
    (by decide) (by decide) A hw (by
      rintro U l b ⟨V,W,r⟩ hl hu
      exact ⟨_,_,r.shear hl hu b,r.toSites⟩)
    (show A P from ⟨Q,R,h⟩) (by decide : 1 ≤ 8) le_rfl h.table.first
  obtain ⟨T,ht⟩ := Residue.table g.table.monic (by decide) (by decide : 0 < 1) hp
    (g.companion (k := 1) (by decide) (by decide) hp)
  obtain ⟨U',V',W',a,h',ha⟩ := (g.toData.toFace.withTable ht).double_side (z := 0)
    (by decide) (by decide) rfl (by omega) (by omega)
  exact ⟨_,_,_,_,⟨h',h.toSites⟩,ha⟩

end J2.SixPair
