module

public import J2.Seven360.Cubic.Isolated
public import J2.Seven360.Cubic.Exclude

/-! # The degree-fifteen crossing with two sevenfold poles -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

theorem track24 (g : Routed P Q H z 3 5 54 18 42 15 3 1 3 2 7
    ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,p⟩ := hp.head.realize
  have hh : 18 = 15+1*l := p.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 3 5 72 54 18 42 15 4 1 3 18 3 at p
  obtain ⟨U,V,J,h,hv⟩ := Cubic.input (d := 3) (γ := 5) g.toBranch p rfl rfl (by omega)
  obtain ⟨_,_,_,_,h,hw,_⟩ := Cubic.witness h (by decide)
    ((GD.unit_order g.col_ne _).trans g.col_order) (Cubic.simple g.toBranch (by omega) rfl)
    hv (by decide)
  exact h.impossible hw

end J2.Seven360
