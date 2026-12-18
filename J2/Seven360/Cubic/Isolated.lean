module

public import J2.Seven360.Cubic.Input

/-! # The ramified parent and the isolated cubic-root angle -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Cubic

theorem track11 (g : Routed P Q H z 3 5 54 18 33 12 3 1 3 2 7
    ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,p⟩ := hp.head.realize
  have hh : 18 = 12+2*l := p.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 3 5 72 54 18 33 12 7 2 3 18 5 at p
  obtain ⟨U,V,J,h,hv⟩ := Cubic.input (d := 2) (γ := 9) g.toBranch p rfl rfl (by omega)
  obtain ⟨hr,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  exact SevenGap.Isolated.exclude ⟨h,hr,hs⟩ (by decide) hv

end J2.Seven360
