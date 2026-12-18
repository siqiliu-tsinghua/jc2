module

public import J2.NestedSix.Input
public import J2.Cluster.Unique

/-! # The index forced by the inner ninefold point is incompatible with the outer fivefold split -/

@[expose] public section
noncomputable section
namespace J2.NestedSix
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow
variable {K : Type*} [Field K] {P Q R U V W H L T : Plane K}
    {f g A B F : K[X]} {a b u v w z J t d : K} {i j n m l k r : ℕ}


variable [CharZero K] [IsAlgClosed K]

theorem track44 (g : Routed P Q H z 3 4 75 15 45 10 5 1 5 4 9 ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨F,l,L,s,ho,hl⟩ := hp.head.orbits
  change PositiveSide P Q F 3 4 90 75 15 45 10 6 1 l 15 5 at s
  obtain ⟨a,_,he⟩ := Cluster.realize s.col_ne ho (by rw [hl]; exact List.mem_singleton_self _)
  have ha : (GD.unitLeading (col F)).rootMultiplicity a = 5 := by
    rw [GD.unit_order s.col_ne,he]
  have hz : (GD.unitLeading (col F)).rootMultiplicity 0 = 10 := by
    rw [GD.unit_order s.col_ne,s.col_zero]
  obtain ⟨b,d,J,hb,hd,hf⟩ := s.coordinates
  obtain ⟨i,hi⟩ := CommonRow.index hf (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  have hv : Index 3 4 15 100 (MvPolynomial.C b*columnAt 6 45 P)
      (MvPolynomial.C d*columnAt 6 60 Q) (GD.unitLeading (col F)) i := hi
  obtain ⟨j,hj,hs⟩ := hv.link g.toBranch (a := 1) s.first.bound s.second.bound hb hd hz
    rfl rfl (by decide) 1
  rw [show candidates 1 3 4 5 4 [9] = [31] by decide +kernel,List.mem_singleton] at hj
  obtain rfl : i = 93 := by omega
  have ht := parent_of_order (r := 3) (D := 15) (by decide) hf.monic.ne_zero hf.first
    (dvd_of_eq ha) a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ :=
    hi.choices ha (hf.chart ha (by decide)) ht (by decide +kernel)
  rw [show (live 3 4 15 5 5 0 1 5).filter (compatible 3 4 15 93) = [] by decide +kernel] at hs
  exact List.not_mem_nil hs

end J2.NestedSix
