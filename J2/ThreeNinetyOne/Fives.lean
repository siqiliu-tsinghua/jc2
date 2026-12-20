module

public import J2.Small360.End
public import J2.Path.SideOrbits

/-! # Four quintuple roots on the side of slope six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles Small360 Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem fourFives {k : ℕ} (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 k
    ⟨110,10,[(⟨110,20,6,1,10⟩,[5, 5, 5])]⟩) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,s,ho,hm⟩ := legs.head.orbits
  have he : 20 = 5+1*l := s.rise
  have hl : l = 15 := by omega
  subst l
  change PositiveSide P Q T 2 3 130 110 20 20 5 6 1 15 10 5 at s
  change Orbits (sectionPoly T) L 1 5 at ho
  have hp (t : K) (ht : 0 < (sectionPoly T).rootMultiplicity t) :
      (sectionPoly T).rootMultiplicity t = 5 := by
    by_cases hn : t = 0
    · rw [hn,ho.order_zero]
    rw [ho.order hn] at ht ⊢
    have hu := (masses_mem L).mpr ⟨t^1,(GD.root_mem ho.ne).mpr ht,rfl⟩
    simpa [hm] using hu
  have hc : Setup 10 5 20 1 1 := .inr (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,hf⟩ := frame_of_orders g hk s hp hc rfl rfl rfl
  exact hf.impossible

theorem track1 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 2
    ⟨110,10,[(⟨110,20,6,1,10⟩,[5, 5, 5])]⟩) : False :=
  fourFives g (by decide)

theorem track4 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 3
    ⟨110,10,[(⟨110,20,6,1,10⟩,[5, 5, 5])]⟩) : False :=
  fourFives g (by decide)

end J2.ThreeNinetyOne
