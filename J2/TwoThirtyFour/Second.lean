module

public import J2.Seventeen.End
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # The direct seventeenfold branch of degree (156,234) -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem second (h : Branch P Q H z 78 2 3 57 21 3 1 6 2 17) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have hc : Seventeen.Column 21 4 (center (z^3) U) (center (z^3) V)
      (center (z^3) W) ((GD.unitLeading (col H)).comp (X+C (z^3))) L := by
    refine ⟨g.translate (z^3),?_,?_,by decide⟩
    · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
        eval_add,eval_X,eval_C,zero_add,hz]
    intro t ht
    rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C]
    obtain ⟨S,hS⟩ := g.clock
    have := hS.no_resonance (t+z^3)
    have := hl (t+z^3) (by simpa using ht)
    omega
  exact hc.impossible

end J2.TwoThirtyFour
