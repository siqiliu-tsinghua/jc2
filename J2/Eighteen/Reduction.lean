module

public import J2.Eighteen.Integer
public import J2.Eighteen.Quadratic.End

/-! # The only remaining split of the eighteenfold column -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}

theorem wide (h : Branch P Q H z 96 2 3 72 24 4 1 24 3 18) :
    ∃ (U V : Plane K) (s : TwoRoots.Coords K) (J : K), Wide U V s J := by
  rcases rows h with ⟨r,U,V,J,u,L,a,c,hr⟩|hw
  · obtain rfl := hr.last
    obtain ⟨A,D,R,B,E,T,F,G,J',u',L',a',c',ht⟩ := hr.standard
    obtain ⟨σ,hs⟩ := ht.data
    exact (Quadratic.exclude hs).elim
  exact hw

end J2.Eighteen
