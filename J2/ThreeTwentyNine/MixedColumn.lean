module

public import J2.ThreeTwentyNine.Full
public import J2.ThreeTwentyNine.TwoNines
public import J2.NineTwelve.Isolated
public import J2.NineTwelve.Exclude

/-! # All mixed columns with a ninth or twelfth order position on the side of slope four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
    {k m : ℕ} {L : K[X]}

theorem final_mixed (g : Branch P Q H z 108 2 3 84 24 4 1 12 3 k)
    (ho : Orbits (GD.unitLeading (col H)) L 1 m) (hl : Opposite.masses L = [12,9]) :
    False := by
  obtain ⟨U,V,R,J,h,_⟩ := Cover.full g (γ := 5) rfl rfl
  obtain ⟨a,_,ha⟩ := Cluster.realize g.col_ne ho (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨b,_,hb⟩ := Cluster.realize g.col_ne ho (show 12 ∈ Opposite.masses L by simp [hl])
  apply NineTwelve.exclude h ((GD.unit_order g.col_ne _).trans ha)
    ((GD.unit_order g.col_ne _).trans hb) (t := 0)
  have ht := ho.total
  rw [h.degree,← Opposite.masses_total,hl] at ht
  rw [ho.order_zero]
  simp at ht
  omega

theorem final_series (g : Routed P Q H z 2 3 84 24 84 24 4 1 12 3 k ⟨84,4,[]⟩) :
    ∃ U V J, Face 2 3 12 3 24 U V (GD.unitLeading (col H)) J ∧ AtIndex U V 48 180 13 0 := by
  obtain ⟨T,ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,R,J,h,hw,_,hz⟩ := single_series g.toBranch ht
    (ht.only_center g.centered (by decide)) (by decide) (N := 180) (by decide)
    (e := 16) rfl (w := 4) (by decide) (.inr ⟨by decide,by decide⟩)
  exact ⟨U,V,J,h,B,R,hw,hz 13 (by decide) (by decide)⟩

theorem fourth (g : Routed P Q H z 2 3 84 24 24 9 3 1 3 2 8
    ⟨84,12,[(⟨84,24,4,1,12⟩,[12, 3])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨U,V,R,J,h⟩ := s.full (γ := 5) rfl rfl (by decide)
  obtain ⟨b,_,hb⟩ := Cluster.realize s.col_ne ho (show 12 ∈ Opposite.masses L by simp [hl])
  obtain ⟨t,_,ht⟩ := Cluster.realize s.col_ne ho (show 3 ∈ Opposite.masses L by simp [hl])
  exact NineTwelve.exclude h (a := 0) ho.order_zero ((GD.unit_order s.col_ne _).trans hb)
    ((GD.unit_order s.col_ne _).trans ht)

theorem thirtieth (g : Routed P Q H z 2 3 84 24 84 24 4 1 12 3 9 ⟨84,4,[]⟩) : False := by
  obtain ⟨L,κ,ho,_,hc⟩ := g.forward
  rw [show (Sieve.Edge.mk 84 24 4 1 12 3 9).corners 2 3 =
    [(0,[9,3,3,3,3]),(0,[9,9,3]),(0,[12,9])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hc' := g.toBranch.column_positions ho
  obtain ⟨U,V,J,h,ht⟩ := final_series g
  rcases hc with ⟨_,hl⟩|⟨_,hl⟩|⟨_,hl⟩
  · exact oneNine h ht hc' hl
  · exact twoNines h ht hc' hl
  exact final_mixed g.toBranch hc' hl

theorem thirtyFirst (g : Routed P Q H z 2 3 84 24 84 24 4 1 12 3 12 ⟨84,4,[]⟩) : False := by
  obtain ⟨L,κ,ho,_,hc⟩ := g.forward
  rw [show (Sieve.Edge.mk 84 24 4 1 12 3 12).corners 2 3 =
    [(0,[12,3,3,3]),(0,[12,9])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hc' := g.toBranch.column_positions ho
  obtain ⟨U,V,J,h,ht⟩ := final_series g
  rcases hc with ⟨_,hl⟩|⟨_,hl⟩
  · exact NineTwelve.single h ht hc' hl
  exact final_mixed g.toBranch hc' hl

end J2.ThreeTwentyNine
