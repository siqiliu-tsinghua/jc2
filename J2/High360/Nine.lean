module

public import J2.High360.Mixed
public import J2.ThreeTwentyNine.TwoNines
public import J2.NineTwelve.Isolated

/-! # The high nine and twelve cases on the horizontal row of size 96 -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

theorem mixed_case (g : Routed P Q H z 2 3 96 24 84 24 4 1 12 3 k ⟨84,4,[]⟩)
    (ho : Orbits (GD.unitLeading (col H)) L 1 m) (hl : Opposite.masses L = [12,9]) : False := by
  obtain ⟨a,_,ha⟩ := Cluster.realize g.col_ne ho (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨b,_,hb⟩ := Cluster.realize g.col_ne ho (show 12 ∈ Opposite.masses L by simp [hl])
  obtain ⟨U,V,J,B,M,h,ht,hm⟩ := data g a
  have hu (x : K) : ((GD.unitLeading (col H)).comp (X+C a)).rootMultiplicity (x-a) =
      (GD.unitLeading (col H)).rootMultiplicity x := by
    rw [order_comp (GD.unit_monic g.col_ne).ne_zero (by simp)]
    simp
  have h₉ := hu a
  rw [sub_self,GD.unit_order g.col_ne,ha] at h₉
  apply mixed h ht hm h₉ ((hu b).trans ((GD.unit_order g.col_ne _).trans hb)) (t := 0-a)
  rw [hu,ho.order_zero]
  have hv := ho.total
  rw [GD.unit_degree g.col_ne,g.col_degree,← Opposite.masses_total,hl] at hv
  simp at hv
  omega

theorem final_series (g : Routed P Q H z 2 3 96 24 84 24 4 1 12 3 k ⟨84,4,[]⟩) :
    ∃ U V J, Face 2 3 12 3 24 U V (GD.unitLeading (col H)) J ∧ AtIndex U V 48 180 13 0 := by
  obtain ⟨T,ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,R,J,h,hw,_,hz⟩ := single_series g.toBranch ht
    (ht.only_center g.centered (by decide)) (by decide) (N := 180) (by decide)
    (e := 16) rfl (w := 4) (by decide) (.inl (by decide))
  exact ⟨U,V,J,h,B,R,hw,hz 13 (by decide) (by decide)⟩

theorem track97 (g : Routed P Q H z 2 3 96 24 84 24 4 1 12 3 9
    ⟨84,4,[]⟩) : False := by
  obtain ⟨L,κ,ho,_,hc⟩ := g.forward
  rw [show (Sieve.Edge.mk 84 24 4 1 12 3 9).corners 2 3 =
    [(0,[9,3,3,3,3]),(0,[9,9,3]),(0,[12,9])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hc' := g.toBranch.column_positions ho
  obtain ⟨U,V,J,h,ht⟩ := final_series g
  rcases hc with ⟨_,hl⟩|⟨_,hl⟩|⟨_,hl⟩
  · exact ThreeTwentyNine.oneNine h ht hc' hl
  · exact ThreeTwentyNine.twoNines h ht hc' hl
  exact mixed_case g hc' hl

theorem track99 (g : Routed P Q H z 2 3 96 24 84 24 4 1 12 3 12
    ⟨84,4,[]⟩) : False := by
  obtain ⟨L,κ,ho,_,hc⟩ := g.forward
  rw [show (Sieve.Edge.mk 84 24 4 1 12 3 12).corners 2 3 =
    [(0,[12,3,3,3]),(0,[12,9])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  have hc' := g.toBranch.column_positions ho
  obtain ⟨U,V,J,h,ht⟩ := final_series g
  rcases hc with ⟨_,hl⟩|⟨_,hl⟩
  · exact NineTwelve.single h ht hc' hl
  exact mixed_case g hc' hl

end J2.High360
