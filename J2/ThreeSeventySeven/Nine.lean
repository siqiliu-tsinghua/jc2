module

public import J2.Nine350.End
public import J2.Path.Apply

/-! # The ninefold orbit on the row of orders 55 and 5 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem ninth (g : Routed P Q H z 4 5 60 15 55 15 5 1 20 4 9 ⟨55,5,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 1) (p := 1) (e := 25)
    (l := 5) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  refine Nine350.selected (U := U) (V := V) (f := f) (J := J) (z := x)
    ⟨h.toFace,h.root,?_,h.window⟩
  intro t ht
  have hl : f.rootMultiplicity t ≤ 5 := (h.masses t).resolve_right (by
    intro he
    have := Cover.two_orders h.monic.ne_zero ht
    rw [he,h.root,h.degree] at this
    omega)
  omega

end J2.ThreeSeventySeven
