module

public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.TwoFiftyTwo.Pair.Ordinary
public import J2.Path.SingleOrbit

/-! # The two sides of height twelve at ratios two to seven and three to seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
open TwoFiftyTwo

theorem third (g : Routed P Q H z 2 7 42 12 24 9 3 1 3 2 4 ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 12 = 9+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 2 7 54 42 12 24 9 6 1 3 30 5 at s
  obtain ⟨U,V,J,h,B,R,hr,hv⟩ := s.next_zero g.toBranch g.centered (d := 3) (t := 4)
    (i := 153) (e := 156) (j := 15) (N := 200) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inr (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  have ht := hr.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  obtain ⟨hz,hs⟩ := TwoThirtyOne.Twin.masses g.toBranch
  by_cases hl : ∀ t, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1
  · exact (lt_irrefl _) ((initial_four.column h hz (by decide) (by decide) hl rfl hr (ht.trans h.first.symm) le_rfl).mp hv)
  push Not at hl
  obtain ⟨w,hn,hm⟩ := hl
  exact ordinary_direct h hz ((hs w).resolve_left (by omega)) hn hr (ht.trans h.first.symm) hv

theorem fourth (g : Routed P Q H z 3 7 42 12 24 9 3 1 3 2 5 ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 12 = 9+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 7 54 42 12 24 9 6 1 3 30 5 at s
  obtain ⟨U,V,J,h,B,R,hr,hv⟩ := s.next_zero g.toBranch g.centered (d := 3) (t := 4)
    (i := 123) (e := 126) (j := 12) (N := 200) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inr (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  have ht := hr.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  exact (lt_irrefl _) ((initial_five.column h hz (by decide) (by decide) hs rfl hr (ht.trans h.first.symm) le_rfl).mp hv)

end J2.ThreeSeventyNine
