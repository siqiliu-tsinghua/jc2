module

public import J2.EightCycles.End

/-! # A twenty-fourfold root and a horizontal complement of mass nine -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem cycles (g : Routed P Q H z 2 3 81 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*27:ℕ)) := h.minimal.horizontal h.left
  have hq : Top (axis 1) Q (↑(3*27:ℕ)) := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hn := h.top_orders.1
  have ha := pow_ne_zero n hn
  obtain ⟨U,V,B,W,J,hf,hw,hb,hx⟩ := g.toBranch.face_piece hp (by decide)
    (e := 12) rfl (N := 96) (by decide) hr
  have hz := (GD.unit_order g.toBranch.col_ne _).trans g.toBranch.col_order
  obtain ⟨h₁,h₂⟩ := EightCycles.order hf hz hw hb
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hn)
    (by decide : 10 < 96) h₁ h₂
  apply h.single_strict (h.only_center g.centered (by decide)) hr ha h₃
    (k := 2) _ (by decide) (by decide)
  norm_num at h₄
  omega

end J2.ThreeTwentyNine
