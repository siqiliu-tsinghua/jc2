module

public import J2.CommonRow.Crossing
public import J2.Path.SideOrbits
public import J2.Path.SideOrders

/-! # The inner sixfold crossing fixes the common index on both sevenfold parents -/

@[expose] public section
noncomputable section
namespace J2.NestedSevens
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W : Plane K} {f g : K[X]} {J z w v : K}

structure Frame (P Q : Plane K) (f : K[X]) (J z : K) : Prop extends
    Face 2 3 14 7 14 P Q f J where
  nz : z ≠ 0
  first_site : f.rootMultiplicity 0 = 7
  second_site : f.rootMultiplicity z = 7

variable [CharZero K] [IsAlgClosed K]

theorem input (g : Routed P Q H z 2 3 98 14 42 7 7 1 7 6 6
    ⟨98,14,[(⟨98,14,8,1,14⟩,[7])]⟩) :
    ∃ U V : Plane K, ∃ h : K[X], ∃ a J : K,
      Frame U V h J a ∧ Level (dir 1 9) U 28 ∧ Index 2 3 14 63 U V h 58 := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨F,l,L,s,ho,hl⟩ := hp.head.orbits
  change PositiveSide P Q F 2 3 112 98 14 42 7 8 1 l 14 7 at s
  obtain ⟨a,ha,he⟩ := Cluster.realize s.col_ne ho (by rw [hl]; exact List.mem_singleton_self _)
  have hz : (GD.unitLeading (col F)).rootMultiplicity 0 = 7 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  obtain ⟨b,d,J,hb,hd,hf⟩ := s.coordinates
  obtain ⟨i,hi⟩ := CommonRow.index hf (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have hv : Index 2 3 14 63 (MvPolynomial.C b*columnAt 8 28 P)
      (MvPolynomial.C d*columnAt 8 42 Q) (GD.unitLeading (col F)) i := hi
  have hs := hv.crossing g.toBranch (a := 1) s.first.bound s.second.bound hb hd hz
    rfl rfl (by decide) (by decide)
  have hw := (Cover.level (γ := 9) (D := 14) (u := 8) (v := 1) (B := 14) rfl rfl s.degrees.left s.first.bound).C_mul b
  rw [show i = 58 by omega] at hi
  exact ⟨_,_,_,_,_,⟨hf,ha,hz,(GD.unit_order s.col_ne a).trans he⟩,hw,hi⟩

end J2.NestedSevens
