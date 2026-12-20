module

public import J2.ThreeEightyNine.FivePencil
public import J2.Eightfold.Elimination.Final

/-! # Excluding the fivefold orbit of the three eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ}

theorem Three.no_orbit_five (g : Three P Q R T f J 5 2) : False := by
  obtain ⟨A,h⟩ := g.five
  obtain ⟨F,L,W,r,hm⟩ := g.mother
  obtain ⟨V,B,D,u,v,w,h,l,m,p⟩ := h.pencil hm
  exact p.impossible

end J2.ThreeEightyNine.Eights
