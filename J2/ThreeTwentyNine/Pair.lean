module

public import J2.ThreeTwentyNine.Side
public import J2.CoupledNines.Pair
public import J2.Path.SideOrbits
public import J2.CommonRow.Crossing

/-! # Two ninth-order roots on the intermediate side of slope four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem third (g : Routed P Q H z 2 3 84 24 24 9 3 1 3 2 8
    ⟨84,12,[(⟨84,24,4,1,12⟩,[9, 3, 3])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨L',h'⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,b,J,ha,hb,h,ht⟩ := s.single_series h' (h'.only_center g.centered (by decide))
    (by decide) (N := 180) (by decide) (e := 16) rfl (w := 4) (by decide)
    (.inr ⟨by decide,by decide⟩)
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 9 := ho.order_zero
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 4 1) P ↑(2*12:ℕ) := s.first.bound
  have hq : Bound (mixed 4 1) Q ↑(3*12:ℕ) := s.second.bound
  have he : i*3 = 12*13 := hi.crossing (a := 1) (v := 4) (α := a) (β := b) g.toBranch
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have hh' : i = 52 := by omega
  subst i
  obtain ⟨_,_,_,hs⟩ := CoupledNines.positions ho hl
  exact CoupledNines.exclude h hs hi (ht 13 (by decide) (by decide))

end J2.ThreeTwentyNine
