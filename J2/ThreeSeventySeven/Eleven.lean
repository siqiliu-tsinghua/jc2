module

public import J2.ThreeSeventySeven.Table
public import J2.Path.RowSite
public import J2.Path.SideSeries
public import J2.Path.SideThird
public import J2.Path.Apply
public import J2.Path.Covered
public import J2.TwoTwentyFive.Eleven

/-! # The six degree 375 tracks reaching an elevenfold root of slope four thirds -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
open Sieve

theorem eleven {U V : Plane K} {J : K} {M B u v a : ℕ}
    (g : Branch P Q H z 125 2 3 M B u v 15 3 11)
    (hf : Face 2 3 15 3 B U V (GD.unitLeading (col H)) J)
    (hp : Cover.Character u v (2*15) U) (hq : Cover.Character u v (3*15) V)
    (ht : AtIndex U V (2*B) 120 16 0) (ha : a*u ≡ 1 [MOD v])
    (he : 2*15+16 ≡ 3*15+u [MOD v])
    (hc : ((Sieve.Edge.mk M B u v 15 3 11).corners 2 3).all (fun t =>
      decide (t.2.sum < 11+11) && t.2.all fun j => decide (j ≤ 5 ∨ j = 11)) = true) : False := by
  obtain ⟨x,hx,hv⟩ := g.covered_zero hf hp hq ht (l := 5)
    (by decide) hc (by decide) (by decide) (by decide) ha he
  exact (TwoTwentyFive.eleven_value (hf.chart hx (by decide)) hv).2 rfl rfl



theorem eight (g : Routed P Q H z 2 3 100 25 45 15 4 1 15 3 11 ⟨100,25,[(⟨100,25,11,2,25⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hleg⟩ := g.legs
  obtain ⟨L,l,s⟩ := hleg.head.realize
  have hh : 25 = 15+2*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 125 100 25 45 15 11 2 5 75 9 at s
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hQ := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hQ.bound
  have hm := pow_ne_zero n hT.top_orders.1
  obtain ⟨x,hx⟩ := only_denominator hT (hT.only_center g.centered (by decide)) hr hm
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨S,W,hW,h0,_,hsrc,hh⟩ := s.expansion hp hr ha hb (e := 86) rfl
    (N := 800) (by decide)
  have h₁ := s.select ha hb rfl rfl hW h0 hsrc (by decide) (by decide)
    (show 80 ≤ 80 from le_rfl) (by decide) (by decide) (SideVanish.light (by decide))
  have hz : entry W 80 49 = 0 := by
    rw [← slice_coeff]
    apply hh.vanish (mul_ne_zero hm hT.top_orders.1) hx (by decide)
      (by decide) (w := 4) _ (by decide)
    intro hn
    exact hT.infinity hr hm hn (by decide) (by decide)
  rw [hz] at h₁
  obtain ⟨h₂,h₃⟩ := PositiveSide.ramified_change a s.first.bound g.toBranch.leading_left.bound
    (B := 15) (d := 3) rfl rfl
  obtain ⟨h₄,h₅⟩ := PositiveSide.ramified_change b s.second.bound g.toBranch.leading_right.bound
    (B := 15) (d := 3) rfl rfl
  have hr' := h₁.next (by decide) (by decide) (by decide : 0 < 1) h₂ h₄
    (j := 2*16) (M := 2*120) (by decide) (by decide)
  rw [h₃,h₅] at hr'
  obtain ⟨Z,R',hZ,_,he⟩ := hr'.unramify (by decide) (by decide) (by decide)
    (by rw [hf.first]; exact hf.monic.pow _) (by rw [hf.first,natDegree_pow,hf.degree])
  exact eleven g.toBranch hf (Cover.from_mixed (by decide) g.toBranch.leading_left.bound a)
    (Cover.from_mixed (by decide) g.toBranch.leading_right.bound b) ⟨Z,R',hZ,he⟩
    (a := 1) (by decide) (by decide) (by decide +kernel)

theorem seventeen (g : Routed P Q H z 2 3 100 25 65 20 4 1 15 3 11 ⟨100,25,[(⟨100,25,7,1,25⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 25 = 20+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 125 100 25 65 20 7 1 5 75 6 at s
  obtain ⟨U,V,J,h,hp,hq,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 3) (t := 4)
    (i := 79) (e := 82) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  exact eleven g.toBranch h hp hq hz (a := 1) (by decide) (by decide) (by decide +kernel)

theorem ten (g : Routed P Q H z 2 3 100 25 55 25 5 2 15 3 11 ⟨55,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 25 := by
    intro t ht
    by_contra! hm
    obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hp⟩ :=
      h.row_site g.centered (by decide) hm (lo := 375) (hi := 377) (by decide) (by decide)
    have hs : (rowSites (afterNine 375 377) 2 3 100 25 55).all
        (fun x => decide (45 < x.2.endpoint)) = true := by
      rw [to377]; decide +kernel
    have hh := of_decide_eq_true (List.all_eq_true.mp hs _ hp)
    have hw := Cover.two_orders h.ne ht
    rw [h.degree,h.order_zero g.centered] at hw
    change (row T).rootMultiplicity t + 55 ≤ 100 at hw
    change 45 < path.endpoint at hh
    omega
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h hc
    (by decide) (N := 120) (by decide) (e := 20) rfl (w := 4) (by decide) (.inl (by decide))
  exact eleven g.toBranch hf hU hV ⟨B,W,hw,he 16 (by decide) (by decide)⟩
    (a := 1) (by decide) (by decide) (by decide +kernel)

theorem eighteen (g : Routed P Q H z 2 3 100 25 85 25 4 1 15 3 11 ⟨85,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 19) rfl (w := 4) (by decide) (.inl (by decide))
  exact eleven g.toBranch hf hU hV ⟨B,W,hw,he 16 (by decide) (by decide)⟩
    (a := 1) (by decide) (by decide) (by decide +kernel)

end J2.ThreeSeventySeven
