module

public import J2.Path.Covered
public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.TwoFiftyTwo.Width
public import J2.TwoTwentyFive.Eleven

/-! # Transfer from integral sides to the terminal indices 15, 12 and 16 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem first (g : Routed P Q H z 2 7 36 9 15 6 3 1 3 2 4
    ⟨36,9,[(⟨36,9,7,1,9⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 9 = 6+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 2 7 45 36 9 15 6 7 1 3 27 6 at s
  obtain ⟨U,V,J,h,hu,hv,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 4) (t := 4)
    (i := 139) (e := 142) (j := 15) (N := 200) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨x,hx,hw⟩ := g.toBranch.covered_zero h hu hv hz (l := 1)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (a := 1) (by decide) (by decide)
  exact lt_irrefl _ ((TwoFiftyTwo.initial_four h hx le_rfl hw).mp rfl)

theorem third (g : Routed P Q H z 3 7 36 9 15 6 3 1 3 2 5
    ⟨36,9,[(⟨36,9,7,1,9⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 9 = 6+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 7 45 36 9 15 6 7 1 3 27 6 at s
  obtain ⟨U,V,J,h,hu,hv,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 4) (t := 4)
    (i := 112) (e := 115) (j := 12) (N := 200) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨x,hx,hw⟩ := g.toBranch.covered_zero h hu hv hz (l := 1)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (a := 1) (by decide) (by decide)
  exact lt_irrefl _ ((TwoFiftyTwo.initial_five h hx le_rfl hw).mp rfl)

theorem seventeenth (g : Routed P Q H z 2 3 75 30 55 25 5 2 15 3 11
    ⟨75,15,[(⟨75,30,4,1,15⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 25+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 105 75 30 55 25 4 1 5 45 3 at s
  obtain ⟨U,V,J,h,hu,hv,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 3) (t := 3)
    (i := 47) (e := 49) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inr ⟨by decide,by decide⟩) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨x,hx,hw⟩ := g.toBranch.covered_zero h hu hv hz (l := 5)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (a := 1) (by decide) (by decide)
  exact (TwoTwentyFive.eleven_value (h.chart hx (by decide)) hw).2 rfl rfl

end J2.ThreeNineteen
