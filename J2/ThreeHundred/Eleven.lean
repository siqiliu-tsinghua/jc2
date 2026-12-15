module

public import J2.Path.Covered
public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.TwoTwentyFive.Eleven

/-! # Five paths ending at the elevenfold corner of slope four thirds -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem eleven {U V : Plane K} {J : K} {M B u v a : ℕ}
    (g : Branch P Q H z 100 2 3 M B u v 15 3 11)
    (hf : Face 2 3 15 3 B U V (GD.unitLeading (col H)) J)
    (hp : Cover.Character u v (2*15) U) (hq : Cover.Character u v (3*15) V)
    (ht : AtIndex U V (2*B) 120 16 0) (ha : a*u ≡ 1 [MOD v])
    (he : 2*15+16 ≡ 3*15+u [MOD v])
    (hc : ((Sieve.Edge.mk M B u v 15 3 11).corners 2 3).all (fun t =>
      decide (t.2.sum < 11+11) && t.2.all fun j => decide (j ≤ 5 ∨ j = 11)) = true) : False := by
  obtain ⟨x,hx,hv⟩ := g.covered_zero hf hp hq ht (l := 5)
    (by decide) hc (by decide) (by decide) (by decide) ha he
  exact (TwoTwentyFive.eleven_value (hf.chart hx (by decide)) hv).2 rfl rfl

theorem nineteenth (g : Routed P Q H z 2 3 80 20 45 15 4 1 15 3 11
    ⟨80,10,[(⟨80,20,7,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 20 = 15+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 100 80 20 45 15 7 1 5 60 6 at s
  obtain ⟨U,V,J,h,hp,hq,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 3) (t := 4)
    (i := 64) (e := 67) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  exact eleven g.toBranch h hp hq hz (a := 1) (by decide) (by decide) (by decide +kernel)

theorem twentyFirst (g : Routed P Q H z 2 3 75 25 55 25 5 2 15 3 11 ⟨55,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 20) rfl (w := 3) (by decide) (.inl (by decide))
  exact eleven g.toBranch hf hU hV ⟨B,W,hw,he 16 (by decide) (by decide)⟩
    (a := 1) (by decide) (by decide) (by decide +kernel)

theorem twentyThird (g : Routed P Q H z 2 3 70 30 55 25 5 2 15 3 11
    ⟨70,10,[(⟨70,30,3,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 25+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 100 70 30 55 25 3 1 5 20 2 at s
  obtain ⟨U,V,J,h,hp,hq,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 1) (t := 3)
    (i := 21) (e := 23) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inr ⟨by decide,by decide⟩) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  exact eleven g.toBranch h hp hq hz (a := 1) (by decide) (by decide) (by decide +kernel)

theorem twentyNinth (g : Routed P Q H z 2 3 80 20 65 20 4 1 15 3 11 ⟨65,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 19) rfl (w := 4) (by decide) (.inl (by decide))
  exact eleven g.toBranch hf hU hV ⟨B,W,hw,he 16 (by decide) (by decide)⟩
    (a := 1) (by decide) (by decide) (by decide +kernel)

end J2.ThreeHundred
