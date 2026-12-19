module

public import J2.ThreeEightyFour.Table
public import J2.ElevenLink.Four
public import J2.CommonRow.Descendants

/-! # Three cubic moments at height 24 and an incompatible eighteenfold index -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles ElevenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track8 (g : Routed P Q H z 3 4 72 24 42 15 3 1 3 2 11 ⟨72,24,[(⟨72,24,10,3,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 15+3*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 96 72 24 42 15 10 3 3 24 7 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_of_side (b := 24) g.toBranch s g.centered
    rfl rfl (by decide) (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.ElevenFace.impossible h.toFace h.mark.root (by decide) (by decide)
    h.mark.simple (h.moment_of_height (by decide) (by decide))

theorem track10 (g : Routed P Q H z 3 4 72 24 51 18 3 1 3 2 11 ⟨72,24,[(⟨72,24,7,2,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 18+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 96 72 24 51 18 7 2 3 24 5 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_of_side (b := 24) g.toBranch s g.centered
    rfl rfl (by decide) (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.ElevenFace.impossible h.toFace h.mark.root (by decide) (by decide)
    h.mark.simple (h.moment_of_height (by decide) (by decide))

theorem track13 (g : Routed P Q H z 3 4 72 24 60 21 3 1 3 2 11 ⟨72,24,[(⟨72,24,4,1,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 21+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 96 72 24 60 21 4 1 3 24 3 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_of_side (b := 24) g.toBranch s g.centered
    rfl rfl (by decide) (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.ElevenFace.impossible h.toFace h.mark.root (by decide) (by decide)
    h.mark.simple (h.moment_of_height (by decide) (by decide))

theorem track14 (g : Routed P Q H z 3 4 72 24 60 24 3 1 12 2 18 ⟨60,6,[]⟩) : False :=
  CommonRow.exclude g.toBranch 2 (by decide +kernel)

end J2.ThreeEightyFour
