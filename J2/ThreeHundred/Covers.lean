module

public import J2.Path.Covered
public import J2.Path.Apply
public import J2.Residue.SingleSeries
public import J2.TwoFifty.First
public import J2.GD.Four45
public import J2.SevenPair.Columns

/-! # The two double covers of height fifteen and the sevenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem fourth (g : Routed P Q H z 2 5 45 15 35 15 5 2 5 3 3 ⟨35,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 20) rfl (w := 3) (by decide) (.inl (by decide))
  obtain ⟨L,κ,hp,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners hp hz
  rw [show (Sieve.Edge.mk 35 15 5 2 5 3 3).corners 2 5 = [(0,[3,3,1])]
    by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have ho := g.toBranch.column_positions hp
  have hd := Opposite.masses_total L
  rw [hc.2] at hd
  rw [← hd] at ho
  exact TwoFifty.two_triples_at hf hU hV ho hc.2 hp.monic
    ⟨B,W,hw,he 16 (by decide) (by decide)⟩

theorem fifth (g : Routed P Q H z 4 5 45 15 35 15 5 2 5 3 4 ⟨35,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 10) rfl (w := 3) (by decide) (.inl (by decide))
  obtain ⟨a,ha,hv⟩ := g.toBranch.covered_zero hf hU hV (a := 1) (l := 1) (i := 6) (N := 120)
    ⟨B,W,hw,he 6 (by decide) (by decide)⟩ (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨F,hF,_⟩ := order_factor hf.monic.ne_zero a
  rw [ha] at hF
  obtain ⟨A,B,R,ht,hd,hr,hdiv⟩ := (hf.chart ha (by decide)).contribution
    hf.first hf.second (hf.centered a) (a := 6) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  exact GD.four_residue ht (by norm_num [hf.jn]) hd hdiv (hr.trans (zero_mul _))

theorem ninth (g : Routed P Q H z 3 5 45 15 42 15 3 1 3 2 7 ⟨42,3,[]⟩) : False := by
  exact SevenPair.extra g.toBranch g.centered.toNormal

end J2.ThreeHundred
