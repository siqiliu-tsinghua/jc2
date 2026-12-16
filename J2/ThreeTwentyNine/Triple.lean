module

public import J2.TwinCubic.Local
public import J2.ThreeTwentyNine.Eight
public import J2.Cover.Masses
public import J2.Residue.SingleSeries

/-! # The single and paired triple roots in the 3:4 case of degree 324 -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem twentySecond (g : Routed P Q H z 3 4 72 9 72 9 9 1 9 8 3 ⟨72,9,[]⟩) : False := by
  classical
  obtain ⟨T,ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,R,J,h,hw,hb,hz⟩ := single_series g.toBranch ht
    (ht.only_center g.centered (by decide)) (by decide) (N := 75) (by decide)
    (e := 18) rfl (w := 8) (by decide) (.inl (by decide))
  rw [h.first] at hb
  have he := hz 11 (by decide) (by decide)
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 72 9 9 1 9 8 3).corners 3 4 =
    [(0,[3,1,1,1,1,1]),(0,[3,3,1,1])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  let f := GD.unitLeading (col H)
  have hs : f.rootMultiplicity 0 = 1 := by
    obtain ⟨h₀,h₁⟩ := Cover.positive_zero g.toBranch
    unfold f
    omega
  obtain ⟨xs,hn,hd,ho',hl⟩ := Cover.large (g.toBranch.column_positions ho) 1
  have ht (x) (hx : x ∈ xs) : f.rootMultiplicity x = 3 := by
    obtain ⟨hm,hh⟩ := ho' x hx
    unfold f
    rcases hc with ⟨_,hc⟩|⟨_,hc⟩ <;> simp [hc] at hm <;> omega
  have hu (x : K) (hx : x ∉ xs) : f.rootMultiplicity x ≤ 1 := by
    by_cases he : x = 0
    · rw [he,hs]
    exact hl x he hx
  have hd' : xs.length = 1 ∨ xs.length = 2 := by
    rw [hd]
    rcases hc with ⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] <;> decide
  rcases hd' with h'|h'
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h'
    exact TwinCubic.isolated h hw hb he hs (ht a (by simp)) fun t hx => hu t (by simp [hx])
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h'
  have hab : a ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  exact TwinCubic.opposite h hw hb he hs (ht a (by simp)) (ht b (by simp)) hab
    fun t ha hb => hu t (by simp [ha,hb])

end J2.ThreeTwentyNine
