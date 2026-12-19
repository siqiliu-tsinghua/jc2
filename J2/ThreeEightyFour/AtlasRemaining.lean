module

public import J2.ThreeEightyFour.AtlasPositive
public import J2.ThreeEightyFour.AtlasEight
public import J2.ThreeEightyFour.AtlasSeven
public import J2.ThreeEightyFour.AtlasSix
public import J2.ThreeEightyFour.AtlasFour

/-! # Only ramified forks remain on path 25 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem System.impossible {A B T D E F G : K[X]} {u v z w J : K} {n : ℕ}
    (h : System n A B T D E F G u v z w J) : False := by
  rcases h.degree with rfl|rfl|rfl|rfl
  · exact eight h
  · exact seven h
  · exact six h
  · exact four h

theorem remaining (g : Routed P Q H z 2 3 96 32 96 32 4 1 32 3 24 ⟨96,32,[]⟩) :
    ∃ U V f a b J, Remaining (K := K) U V f a b J := by
  refine (separate g).resolve_left ?_
  rintro ⟨n,A,B,T,D,E,F,G,u,v,z,w,J,h⟩
  exact h.impossible

end J2.ThreeEightyFour.Atlas
