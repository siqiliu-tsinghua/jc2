module

public import J2.CommonRow.Compatible
public import J2.Path.SideOrbits

/-! # A common index of one hundred rules out every split on the nine-halves side -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

open Cluster CommonRow

theorem nineHalves (g : Routed P Q H z 3 4 64 16 28 8 4 1 4 3 3
    ⟨64,16,[(⟨64,16,9,2,16⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,l,L,s,ho,hl⟩ := hh.head.orbits
  change PositiveSide P Q R 3 4 80 64 16 28 8 9 2 l 16 7 at s
  obtain ⟨α,β,J,ha,hb,h⟩ := s.coordinates
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 8 := ho.order_zero
  obtain ⟨w,_,hw⟩ := Cluster.realize s.col_ne ho
    (show 4 ∈ Opposite.masses L by simp [hl])
  have hz := (GD.unit_order s.col_ne w).trans hw
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have he := hi.ramified_four (a := 1) g.toBranch s.first.bound s.second.bound ha hb h₀
    rfl rfl (by decide) rfl (by decide) h.equation h.jn
  obtain rfl : i = 100 := by omega
  have hc := h.chart hz (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := hi.choices hz hc hc.parent_index (by decide +kernel)
  rw [show (live 3 4 16 7 4 0 1 4).filter (compatible 3 4 16 100) = [] by decide +kernel] at hm
  exact List.not_mem_nil hm

end J2.ThreeTwentyThree
