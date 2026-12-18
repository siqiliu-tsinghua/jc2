module

public import J2.CommonRow.Link
public import J2.Path.SideOrbits
public import J2.Path.SideOrders

/-! # The sixfold crossing fixes the index on both intermediate sides -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem track21 (g : Routed P Q H z 2 3 105 15 40 10 5 1 10 4 6 ⟨105,15,[(⟨105,15,13,1,15⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨F,l,L,s,ho,hl⟩ := hp.head.orbits
  change PositiveSide P Q F 2 3 120 105 15 40 10 13 1 l 90 12 at s
  obtain ⟨a,_,he⟩ := Cluster.realize s.col_ne ho (by rw [hl]; exact List.mem_singleton_self _)
  have hz : (GD.unitLeading (col F)).rootMultiplicity 0 = 10 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  obtain ⟨b,d,J,hb,hd,hf⟩ := s.coordinates
  obtain ⟨i,hi⟩ := CommonRow.index hf (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have hv : Index 2 3 90 438 (MvPolynomial.C b*columnAt 13 180 P)
      (MvPolynomial.C d*columnAt 13 270 Q) (GD.unitLeading (col F)) i := hi
  obtain ⟨j,hj,hs⟩ := hv.link g.toBranch (a := 8) s.first.bound s.second.bound hb hd hz
    rfl rfl (by decide) 1
  rw [show candidates 1 2 3 10 4 [6] = [45] by decide +kernel,List.mem_singleton] at hj
  have hh := hv.dvd (by omega) a
  rw [GD.unit_order s.col_ne,he] at hh
  omega

end J2.NestedSix
