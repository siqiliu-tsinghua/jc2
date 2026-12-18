module

public import J2.ThreeSixty.Table
public import J2.ElevenLink.Link
public import J2.Path.Apply
public import J2.Path.SingleOrbit
public import J2.Residue.SingleSeries
public import J2.Path.RowSite

/-! # Three paths carrying a third-order pole at an elevenfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem elevenDouble (g : Routed P Q H z 3 4 72 18 33 12 3 1 3 2 11 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 90 60 18 33 12 9 2 3 42 7 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht := hT.minimal.horizontal hT.left
  have hu := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hu.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := ElevenLink.link_bounded g.toBranch s (d := 3) (by decide) rfl rfl
    (l' := 3) (SideVanish.light (by decide)) (by decide) (by decide) (by decide)
    ⟨by decide,hz,hs⟩ ht hr (mul_ne_zero ha hne) (fun _ => s.col_order_le)
  exact hT.single_strict (hT.only_center g.centered (by decide)) hr ha hn hord
    (by decide) (by decide)

theorem elevenDirect (g : Routed P Q H z 3 4 75 15 42 15 3 1 3 2 11 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hu : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 15 := by
    intro t ht
    by_contra! hm
    obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hp⟩ :=
      h.row_site g.centered (by decide) hm (lo := 360) (hi := 360) (by decide) (by decide)
    have hs : (rowSites (afterNine 360 360) 3 4 75 15 42).all
        (fun x => decide (33 < x.2.endpoint)) = true := by
      rw [to360]
      decide +kernel
    have hl := of_decide_eq_true (List.all_eq_true.mp hs _ hp)
    have hh := Cover.two_orders h.ne ht
    rw [h.order_zero g.centered,h.degree] at hh
    change 33 < path.endpoint at hl
    change (row T).rootMultiplicity t + 42 ≤ 75 at hh
    omega
  obtain ⟨U,V,B,W,J,hf,hw,_,he⟩ := single_series g.toBranch h hu (by decide)
    (N := 40) (by decide) (e := 6) rfl (w := 4) (by decide) (.inl (by decide))
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  exact ElevenLink.third hf ⟨by decide,hz,hl⟩ hw (he 3 (by decide) (by decide))

theorem elevenSide (g : Routed P Q H z 3 4 72 18 42 15 3 1 3 2 11 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 15+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 90 54 18 42 15 4 1 3 18 3 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht := hT.minimal.horizontal hT.left
  have hu := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hu.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := ElevenLink.link_bounded g.toBranch s (d := 1) (by decide) rfl rfl
    (l' := 3) (SideVanish.light (by decide)) (by decide) (by decide) (by decide)
    ⟨by decide,hz,hs⟩ ht hr (mul_ne_zero ha hne) (fun _ => s.col_order_le)
  exact hT.single_strict (hT.only_center g.centered (by decide)) hr ha hn hord
    (by decide) (by decide)

end J2.ThreeSixty
