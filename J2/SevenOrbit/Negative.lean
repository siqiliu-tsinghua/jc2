module

public import J2.SevenOrbit.Defect

/-! # The critical product at infinity has order at most 3025 in the square-root parameter -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K L : Type*} [Field K] [Field L] {P Q H R U V : Plane K} {z J w α β : K} {f : Polynomial K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {S : Finset K}

theorem Jet.value (g : Jet P Q) (h : Point K L) :
    h.AtMost 15 (h.total 1 P Q) := by
  obtain ⟨d,A,B,hd,hl,hc⟩ := g.combo
  obtain ⟨j,hj,he⟩ := g.equation
  have ht := h.separate_jac (by decide : 0 < 1) he hj
  have hu := Point.lower_combo (h.line_lift P (by decide : 0 < 1))
    (h.line_lift Q (by decide : 0 < 1)) (base_nz g.left (by decide))
    (base_nz g.right (by decide)) ht hd hc
  rw [Point.AtMost]
  refine le_trans ?_ hu
  exact (pow_le_pow_iff_right_of_lt_one₀ h.rp h.small).mpr (by omega)

namespace Model

variable (g : Model P Q f z w J)
include g

theorem single (h : Point K L) (ht : α = w ∨ α = -w) :
    h.AtMost 1472 (h.single 1 (retreat 1 2 64 P) (retreat 1 2 96 Q) α) := by
  have hw := g.widthAt ht
  exact h.transfer (i := 1) (a := 1) (b := 1) (m := 32) (n := 48) (j := 47)
    (by decide) (by decide) (by decide) hw.p hw.q (g.ordP _ ht) (by decide) rfl rfl
    ((g.jet ht).value h)

set_option maxRecDepth 4096 in
theorem negative (h : Point K L) :
    h.AtMost 3025 (h.cross h.e (retreat 1 2 64 P) (retreat 1 2 96 Q)) := by
  have hu := g.unitBack
  have hd := hu.border_degree
  have hs := h.separate_local (by decide : 0 < 1) g.source g.source_ne
  have ht := h.pair (by decide : 0 < 1) hd (by decide) hs (neg_ne_self.mpr g.wn).symm
    (g.ordP _ (.inl rfl)) (g.ordP _ (.inr rfl)) (by decide) (by decide)
    (g.single h (.inl rfl)) (g.single h (.inr rfl))
  have hh := h.total_cross (Q := retreat 1 2 96 Q) (by decide : 0 < 1) (base_nz hd (by decide))
    ((h.top (m := 63) hu _).1.trans (base_degree hd).symm)
  rw [pow_one] at hh
  rw [hh] at ht
  exact ht

end Model

end J2.SevenOrbit
