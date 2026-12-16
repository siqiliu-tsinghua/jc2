module

public import J2.ThreeTwentyNine.Side
public import J2.TwinNine.End
public import J2.OneFortyFour.LocalNine

/-! # The two nines at slope six and the isolated nine at slope four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


theorem first (g : Routed P Q H z 2 3 90 18 24 9 3 1 3 2 8
    ⟨78,6,[(⟨78,18,6,1,6⟩,[9])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨L',h'⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,b,J,ha,hb,h,ht⟩ := s.single_series h' (h'.only_center g.centered (by decide))
    (by decide) (N := 180) (by decide) (e := 36) rfl (w := 5) (by decide) (.inl (by decide))
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 9 := ho.order_zero
  obtain ⟨w,hw,h₉⟩ := Cluster.realize s.col_ne ho
    (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 6 1) P ↑(2*30:ℕ) := s.first.bound
  have hq : Bound (mixed 6 1) Q ↑(3*30:ℕ) := s.second.bound
  have he : i*3 = 30*13 := hi.crossing (a := 3) (v := 6) (α := a) (β := b) g.toBranch
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have hh' : i = 130 := by omega
  subst i
  exact TwinNine.noncancel h hw h₀ ((GD.unit_order s.col_ne w).trans h₉) hi
    (ht 33 (by decide) (by decide))

theorem isolatedNine (h : Face 2 3 12 3 24 P Q f J)
    (hr : AtIndex P Q 48 75 13 0) (ho : f.rootMultiplicity z = 9)
    (hl : ∀ x : K, x ≠ z → f.rootMultiplicity x ≤ 4) : False := by
  obtain ⟨B,W,hw,hz⟩ := hr
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hv := hw.select (z := z) (k := 18) (i := 13)
    (by rw [hb,order_pow h.monic.ne_zero,ho]) (by decide) (by decide) (by decide)
    h.source (by
      intro x hx _
      have := hl x hx
      rw [hb,order_pow h.monic.ne_zero]
      constructor <;> omega)
  rw [hz] at hv
  exact OneFortyFour.nine_value (h.chart ho (by decide)) hv

theorem second (g : Routed P Q H z 2 3 84 24 24 9 3 1 3 2 8
    ⟨84,12,[(⟨84,24,4,1,12⟩,[3, 3, 3, 3, 3])]⟩) : False := by
  classical
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hp.head.orbits
  obtain ⟨T',ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨_,_,_,_,_,h,hr⟩ := s.single_series ht (ht.only_center g.centered (by decide))
    (by decide) (N := 75) (by decide) (e := 16) rfl (w := 4) (by decide)
    (.inr ⟨by decide,by decide⟩)
  apply isolatedNine h (hr 13 (by decide) (by decide)) (z := 0) ho.order_zero
  intro w hw
  rw [ho.order hw,pow_one]
  by_cases hn : 0 < L.rootMultiplicity w
  · have hm := (Opposite.masses_mem L).mpr ⟨w,(GD.root_mem ho.ne).mpr hn,rfl⟩
    simp [hl] at hm
    omega
  omega

end J2.ThreeTwentyNine
