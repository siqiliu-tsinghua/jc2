module

public import J2.QuarticSeven.Transfer
public import J2.TripleSpectrum.End

/-! # Exclusion of the sevenfold center on the (3,5) face of degree 300 -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W G H : Plane K} {z w v J : K} {i j p q : ℕ}

theorem impossible (h : Branch P Q H z 60 3 5 50 10 7 1 20 6 7) : False := by
  obtain ⟨w,A,B,L,t⟩ := input h
  exact t.impossible

end J2.QuarticSeven
