module

public import J2.RatioMoment.AtTie
public import J2.Five360.Reduction
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # A pair of missing coefficients at the same quintuple root -/

@[expose] public section
noncomputable section
namespace J2.Five360
open Polynomial Residue Poles
open scoped Classical

universe u

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem angular (g : Branch P Q H z 72 4 5 63 9 9 1 18 8 5) (test : Test.{u}) : False := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨P,Q,R,J,h,_,_⟩ := Cover.full g (γ := 10) rfl rfl
  have hs : Sieve.children 4 5 18 8 5 (Sieve.survives 4 5 5) = false := by decide +kernel
  obtain ⟨U,V,path,hh,t⟩ := (h.chart hz (by decide)).forced (a := 7) (b := 2) hs (by decide) rfl
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero (z^9)
  rw [hz] at hG
  have hA := t.endForm hh path h.first h.second (h.centered _) hG (d := 1) rfl (by decide) rfl
  have m := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 1) 1
    (by decide) (by decide) (by decide) (by decide)
  have m₂ := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 2) 2
    (by decide) (by decide) (by decide) (by decide)
  have hq := m.quiet_light (i := 21) (N := 320) (by decide) (by decide) hl
    (by decide) hs (by decide : Nat.Coprime 7 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hq₂ := m₂.quiet_light (i := 42) (N := 400) (by decide) (by decide) hl
    (by decide) hs (by decide : Nat.Coprime 7 2) rfl
    (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨W,hd,hr,hv⟩ := m.at_tie (w := 0) (i := 21) (N := 320) (by decide)
    (by decide) path t hA.da rfl (by decide) (by decide) hq
  obtain ⟨W₂,hd₂,hr₂,hv₂⟩ := m₂.at_tie (w := 1) (i := 42) (N := 400) (by decide)
    (by decide) path t hA.da rfl (by decide) (by decide) hq₂
  obtain ⟨f,g,H⟩ := hA.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 22) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 H.rp (by decide : 0 < 7) H.jet.base
  exact reduced H hl hl'
    (H.missing (p := 1) (j := 1) (w := 0) (d := 3) (by decide) (by decide) (by decide)
      rfl rfl hd hr hv (hl.lower (by decide)))
    (H.missing (p := 2) (j := 2) (w := 1) (d := 6) (by decide) (by decide) (by decide)
      rfl rfl hd₂ hr₂ hv₂ (squared hl)) test

end J2.Five360
