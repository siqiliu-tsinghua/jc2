module

public import J2.ElevenLink.Link
public import J2.Path.Apply
public import J2.Path.SingleOrbit

/-! # Transporting the third residue through the 9 to 2 side at degree 312 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFourteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem first (g : Routed P Q H z 3 4 60 18 33 12 3 1 3 2 11
    ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 78 60 18 33 12 9 2 3 42 7 at s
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

end J2.ThreeFourteen
