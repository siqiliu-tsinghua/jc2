module

public import J2.DoubleTests.Chart
public import J2.DoubleTests.Exclude
public import J2.Transfer.Period
public import J2.Path.Witness

/-! # Lowering the fourfold cover to slope three -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}

structure Sheet (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 11 7 33 3 P Q R f J where
  fixed : f.rootMultiplicity 0 = 1
  gridP : Grid P 1 4 22
  gridQ : Grid Q 1 4 33

variable [CharZero K] [IsAlgClosed K]

theorem lower (h : Branch P Q H z 121 2 3 88 33 11 4 11 7 k) :
    ∃ U V R J, Sheet U V R (GD.unitLeading (col H)) J := by
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨P,Q,R,J,t,hp,hq⟩ := DoubleTests.on_grid h (γ := 15) rfl rfl (A := 1) (by decide)
  have hz : 0 < (GD.unitLeading (col H)).rootMultiplicity 0 := by omega
  have hu : (GD.unitLeading (col H)).rootMultiplicity 0 < 33 := by omega
  have hw : DoubleTests.Spaced 7 3 3 4 := by decide +kernel
  obtain ⟨U,V,W,g,h₁,h₂⟩ := DoubleTests.descend t (by decide) (by decide)
    (by decide) hz hu (by decide : 0 < 3) (by decide) hp hq (by
      intro U V R w e hg hx hy hl
      exact hw.pure (by decide) (by decide) (e.outer_orders (by decide) (by decide)
        (by decide) hz hu).2 hg rfl (by decide)
        e.equation e.jn rfl (by decide) hx hy hl)
  exact ⟨_,_,_,_,g,h₀,h₁,h₂⟩

namespace Sheet

abbrev back (P : Plane K) := invert 3 66 P
abbrev other (Q : Plane K) := invert 3 99 Q

variable (h : Sheet P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_source : Source (back P) (other Q) 176 264 (-4) :=
  h.table.source h.source (by decide) rfl rfl

omit [CharZero K] [IsAlgClosed K] in
theorem grid : Grid (back P) 0 4 0 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have hl : Bound (dir 1 ↑(3:ℕ)) P (↑(66:ℕ)*↑(3:ℕ)) := h.table.first
  have hw := hl e he
  rw [idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr hw),wt_dir]
  have hh := h.gridP _ he
  norm_num at hh ⊢
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall P 22 7 (f^2) := by
  have hn := pow_ne_zero 2 h.monic.ne_zero
  refine ⟨by decide,by decide,layer_border h.first hn _,
    not_full_of_order hn (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.fixed]; decide
  · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree,h.fixed]; decide
  rw [natDegree_pow,h.degree]; decide

theorem orders : OuterOrders P 66 22 :=
  (h.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by rw [h.fixed]; decide) (by rw [h.fixed]; decide)).2

theorem top : Top (dir 1 3) P 198 :=
  top_of_mem h.table.first h.orders.vertex (by norm_num [wt_idx])

omit [CharZero K] [IsAlgClosed K] in
theorem rim : border (back P) = faceCol (dir 1 3) 198 P :=
  h.table.first.border_reindex 1

omit [CharZero K] [IsAlgClosed K] in
theorem degree_back : (border (back P)).natDegree = 66 :=
  (h.table.monic.invert h.table.first).border_degree

theorem inherits (z : K) : 22 ∣ (border (back P)).rootMultiplicity z := by
  rw [h.rim]
  exact h.orders.orders (by decide) (by decide) (by decide) h.top z

omit [CharZero K] [IsAlgClosed K] in
theorem shear (z : K) :
    ∃ W, Sheet (subst (x K) (shiftY 3 z) P) (subst (x K) (shiftY 3 z) Q) W f J :=
  ⟨_,h.toData.shear (by decide : 0 < 3) le_rfl z,h.fixed,h.gridP.shift (by decide) z,
    h.gridQ.shift (by decide) z⟩

end Sheet

end J2.Orbit363
