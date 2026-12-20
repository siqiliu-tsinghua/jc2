module

public import J2.ThreeNinetyEight.Table
public import J2.ThreeEights.Response
import J2.CommonRow.Crossing
import J2.Path.SideOrbits
import J2.PowerTrace.Side

/-! # Three octuple centres on the degree 396 side of slope five -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

theorem track9 (g : Routed P Q H z 2 3 108 24 28 8 4 1 4 3 7
    ⟨108,12,[(⟨108,24,5,1,12⟩,[8,8])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,s,ho,hl⟩ := legs.head.orbits
  have hr : 24 = 8+1*l := s.rise
  obtain rfl : l = 16 := by omega
  change PositiveSide P Q T 2 3 132 108 24 28 8 5 1 16 12 4 at s
  obtain ⟨α,β,R,J,hα,hβ,h⟩ := s.full_coordinates (γ := 6) rfl rfl (by decide)
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 8 := ho.order_zero
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have he : i*4 = 12*17 := hi.crossing (a := 1) (v := 5) (α := α) (β := β) g.toBranch
    s.first.bound s.second.bound hα hβ h₀ rfl rfl (by decide) (by decide)
  obtain rfl : i = 51 := by omega
  have hc : L.roots.toFinset.card = 2 := by
    have := congrArg List.length hl
    simpa [Opposite.masses] using this
  obtain ⟨a,b,hab,ht⟩ := Finset.card_eq_two.mp hc
  have point (x : K) (hx : x ∈ L.roots.toFinset) :
      x ≠ 0 ∧ (GD.unitLeading (col T)).rootMultiplicity x = 8 := by
    have hn : x ≠ 0 := by
      rintro rfl
      exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hx))
    have hm := (Opposite.masses_mem L).mpr ⟨x,hx,rfl⟩
    exact ⟨hn,by rw [ho.order hn]; simpa [hl] using hm⟩
  obtain ⟨ha,h₁⟩ := point a (by simp [ht])
  obtain ⟨hb,h₂⟩ := point b (by simp [ht])
  exact ThreeEights.impossible h ha hb hab h₀ h₁ h₂ hi

end J2.ThreeNinetyEight
