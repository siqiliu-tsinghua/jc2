module

public import J2.Poles.PrincipalPlace
public import J2.Fourteen.End
public import J2.FourteenPlace.Window
public import J2.Path.Apply

/-! # The additional horizontal place of the fourteenfold corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

open Fourteen

theorem thirteenth (g : Routed P Q H z 4 5 45 15 42 15 3 1 3 2 14 ⟨42,3,[]⟩) : False := by
  have w := g.centered.toNormal
  obtain ⟨U,V,f,W,J,h,hp,_,hr⟩ := principal_with_orders g.toBranch w rfl
    (n := 12) rfl (.inl (by decide))
  have pack {A B : Plane K} (t : Principal 4 5 3 2 15 14 12 A B f W J) :
      Column A B f J :=
    ⟨⟨t.face (by decide) (by decide) (by decide) (by decide),t.root⟩,t.poly.height,t.secondHeight⟩
  obtain ⟨z,hz,ho⟩ := principal_place g.toBranch w (by decide) h.top h.poly.origin hr
  have hn := (pack h).pole (Fourteen.third K) h.poly
  obtain ⟨A,B,t,hA,he⟩ := h.lower_preserve hn (by decide) hp
  have hB := t.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have v := pack t
  have hx : Frame 4 A := narrow ⟨hA,t.poly.height⟩ v.end_form.1.first
  have hy : Frame 5 B := narrow ⟨hB,t.secondHeight⟩ v.end_form.1.second
  obtain ⟨Z,hZ⟩ := FourteenPlace.window v t.poly.origin
  exact (hZ.complete v hx hy t.poly.origin t.other_top t.top hz (he ▸ ho)).exclude

end J2.ThreeHundred
