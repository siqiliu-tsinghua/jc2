module

public import J2.ElevenLink.Frame
public import J2.TwoForty.Eighth
public import J2.Path.Apply

/-! # The double cover at the elevenfold corner of degree 288 -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

theorem sixth (g : Routed P Q H z 3 4 54 18 33 12 3 1 3 2 11
    ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 72 54 18 33 12 7 2 3 18 5 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame g.toBranch s g.centered rfl rfl (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.AtEleven.impossible ⟨h.toFace,h.mark.root,h.mark.simple,h.p.right,h.q.right⟩
    h.p.left h.q.left

end J2.ElevenLink
