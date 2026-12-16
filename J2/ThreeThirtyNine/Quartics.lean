module

public import J2.RatioMoment.Heavy
public import J2.Path.Apply
public import J2.GD.LinearResidue

/-! # The two quartics in the presence of a second horizontal root -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

open scoped Classical

theorem quartics (g : Routed P Q H z 2 7 36 12 33 12 3 1 3 2 4 ⟨33,3,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 3) (p := 1)
    (e := 6) (l := 1) (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 4).card ≤ 2 := by have := h.count; omega
  have hv := h.quiet (i := 5) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl (d := 1) rfl (by decide)
    (w := 2) rfl (by decide)
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 1)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

end J2.ThreeThirtyNine
