module

public import J2.FourHundred.Table
public import J2.Path.SideSeries
public import J2.Path.Covered
public import J2.TwoFifty.First
public import J2.GD.Four45

/-! # A common integral side above the two double covers of height fifteen -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track7 (g : Routed P Q H z 2 5 60 20 35 15 5 2 5 3 3 ⟨60,10,[(⟨60,20,5,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 20 = 15+1*l := s.rise
  obtain rfl : l = 5 := by omega
  change PositiveSide P Q L 2 5 80 60 20 35 15 5 1 5 40 4 at s
  obtain ⟨U,V,J,hf,hU,hV,h0⟩ := s.next_zero_character g.toBranch g.centered (d := 5) (t := 3)
    (i := 123) (e := 125) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨L,κ,hp,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners hp hz
  rw [show (Sieve.Edge.mk 35 15 5 2 5 3 3).corners 2 5 = [(0,[3,3,1])]
    by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ho := g.toBranch.column_positions hp
  have hd := Opposite.masses_total L
  rw [hc.2] at hd
  rw [← hd] at ho
  exact TwoFifty.two_triples_at hf hU hV ho hc.2 hp.monic
    h0

theorem track9 (g : Routed P Q H z 4 5 60 20 35 15 5 2 5 3 4 ⟨60,10,[(⟨60,20,5,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 20 = 15+1*l := s.rise
  obtain rfl : l = 5 := by omega
  change PositiveSide P Q L 4 5 80 60 20 35 15 5 1 5 40 4 at s
  obtain ⟨U,V,J,hf,hU,hV,h0⟩ := s.next_zero_character g.toBranch g.centered (d := 5) (t := 3)
    (i := 43) (e := 45) (j := 6) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨a,ha,hv⟩ := g.toBranch.covered_zero hf hU hV (a := 1) (l := 1) (i := 6) (N := 120)
    h0 (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,hF,_⟩ := order_factor hf.monic.ne_zero a
  rw [ha] at hF
  obtain ⟨A,B,R,ht,hd,hr,hdiv⟩ := (hf.chart ha (by decide)).contribution
    hf.first hf.second (hf.centered a) (a := 6) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  exact GD.four_residue ht (by norm_num [hf.jn]) hd hdiv (hr.trans (zero_mul _))

end J2.FourHundred
