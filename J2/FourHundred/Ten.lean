module

public import J2.FourHundred.Table
public import J2.FourHundred.SevenRead
import J2.Poles.SideFace
import J2.Path.SideSeries
import J2.Path.SideOrbits
import J2.Approx.Window

/-! # A pair of sevenfold points below the two light groups of five -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track10 (g : Routed P Q H z 3 4 75 25 35 15 5 2 5 3 7
    ⟨75,25,[(⟨75,25,4,1,25⟩,[5,5])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hm⟩ := legs.head.orbits
  change PositiveSide P Q L 3 4 100 75 25 35 15 4 1 l 25 3 at s
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨α,β,J,ha,hb,h⟩ := s.coordinates
  obtain ⟨a,b,J',ha',hb',h'⟩ := Cover.face_coordinates g.toBranch
  obtain ⟨w,hw,hr,hl⟩ := g.toBranch.orbit_bound (l := 1) (by decide) (by decide +kernel)
  apply SevenPair.exclude h' (by decide)
    (Cover.from_mixed g.edge.pos g.leading_left.bound a)
    (Cover.from_mixed g.edge.pos g.leading_right.bound b) hw hr hl
  have ht : PairColumns.Series (Q^1) (P^2) (_^1) (_^2) (1*(4*25)) 4 1 54 :=
    RatioMoment.powers_series (hT.minimal.horizontal_right hT.right)
    s.second.bound s.first.bound s.vp' hb ha (by
      intro n
      rw [slice_border,map_pow,h.second,← show (((GD.unitLeading (col L))^4)^n).natDegree =
          n*(4*25) by rw [natDegree_pow,natDegree_pow,h.degree]]
      exact ((h.monic.pow 4).pow n).coeff_natDegree)
    (n := 1) (p := 2) (e := 54) (by decide) rfl
  refine SevenPair.Window.read (f := GD.unitLeading (col H)) ?_ hT g.centered ht
  refine ⟨⟨_,_,h,ho.order_zero,?_⟩,⟨_,h'⟩,?_,?_⟩
  · intro t ht
    rw [GD.unit_order s.col_ne]
    exact s.bound_of_masses ho hm (a := 5) (by decide) _ ht
  · intro t ht
    by_cases hh : t^2 = w^2
    · exact Or.inr (hr t hh)
    exact Or.inl (le_antisymm (hl t hh) ht)
  have h₁ := s.first.bound
  have h₂ := s.second.bound
  rw [Nat.cast_one] at h₁ h₂
  obtain ⟨p,hp⟩ := h₁.parent_gap α (d := 3) (m := 45) g.leading_left.bound rfl rfl
  obtain ⟨q,hq⟩ := h₂.parent_gap β (d := 3) (m := 60) g.leading_right.bound rfl rfl
  refine ⟨by decide,by decide,by decide,q,p.inward_power 2,b/β,(a/α)^2,
    div_ne_zero hb' hb,pow_ne_zero _ (div_ne_zero ha' ha),?_,?_⟩
  · rw [Nat.cast_one,Cluster.focus,hq,← mul_assoc,← map_mul,div_mul_cancel₀ _ hb]
  · rw [Nat.cast_one,show 90 = 2*45 by decide,p.focus_power,map_pow,← mul_pow,
      Cluster.focus,hp,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha]

end J2.FourHundred
