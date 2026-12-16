module

public import J2.ElevenLink.Four

/-! # The cubic moment for the elevenfold root on three paths of height twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles ElevenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

private theorem exclude {B v : ℕ} {f : K[X]} {J : K} (h : Frame B v P Q f J)
    (hb : 13 ≤ B) (hn : 3*v+3 ≤ B) (hu : B < 30) : False :=
  TwoForty.ElevenFace.impossible h.toFace h.mark.root hb hu h.mark.simple
    (h.moment_of_height hb hn)

theorem double (g : Routed P Q H z 3 4 63 21 42 15 3 1 3 2 11
    ⟨63,21,[(⟨63,21,7,2,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 15+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 84 63 21 42 15 7 2 3 21 5 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_of_side (b := 21) g.toBranch s g.centered
    rfl rfl (by decide) (by decide) ⟨by decide,hz,hs⟩
  exact exclude h (by decide) (by decide) (by decide)

theorem simple (g : Routed P Q H z 3 4 63 21 51 18 3 1 3 2 11
    ⟨63,21,[(⟨63,21,4,1,21⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 18+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 84 63 21 51 18 4 1 3 21 3 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_of_side (b := 21) g.toBranch s g.centered
    rfl rfl (by decide) (by decide) ⟨by decide,hz,hs⟩
  exact exclude h (by decide) (by decide) (by decide)

theorem direct (g : Routed P Q H z 3 4 63 21 60 21 3 1 3 2 11 ⟨60,3,[]⟩) : False := by
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame_direct (B := 21) g.toBranch g.centered
    (by decide) ⟨by decide,hz,hs⟩
  exact exclude h (by decide) (by decide) (by decide)

end J2.ThreeThirtyNine
