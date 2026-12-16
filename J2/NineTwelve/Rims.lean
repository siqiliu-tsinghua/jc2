module

public import J2.NineTwelve.Exterior

/-! # Two simultaneous bounds on the mixed ninth and twelfth order column -/

@[expose] public section
noncomputable section
namespace J2.NineTwelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R U V T W G A B : Plane K} {J u v w p q z a b l c d e t : K}
    {f g L M : K[X]} {m n i j k N : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

/-- The clock three descent works despite the non-coprime pair (12,3). -/
theorem rims (h : Data 2 3 12 3 24 5 P Q R f J)
    (hz : f.rootMultiplicity z = 12) (ht : f.rootMultiplicity t = 3) :
    ∃ U V W d, Data 2 3 12 3 24 1 U V W f J ∧ Rim 24 U d ∧ Rim 36 V d := by
  have ho : DoubleRim.Exterior 2 3 12 24 5 f J := by
    intro A B W g
    exact outside g.toFace hz ht
  obtain ⟨U,V,W,d,g,hp,hq,hu,hv⟩ := DoubleRim.rims_of_orders h rfl ho (by decide)
  obtain ⟨T,s⟩ := Residue.table g.table.monic (by decide) (γ := 1) (by decide) hp hq
  exact ⟨U,V,T,d,g.toFace.withTable s,hu,hv⟩

end J2.NineTwelve
