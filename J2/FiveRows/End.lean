module

public import J2.FiveRows.Eliminate

/-! # Three simple fivefold orbits are impossible on the six-fifths slope -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Sixteen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

theorem simple (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40)
    (hs : Opposite.masses L = [1,1,1]) : False := by
  obtain ⟨O,hO,T,g,hg,ha⟩ := normalized h hl hs
  obtain ⟨V,hv⟩ := hg.complete ha
  exact Eliminate.contradiction hv

theorem remaining (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 16) :
    ∃ U V W G : Plane K, ∃ f L J b, Fifth U V W G f L J b ∧
      Level (dir 1 1) U 40 ∧ Opposite.masses L = [2,1] := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Sixteen.reduce h
  obtain ⟨U,V,W,t,hu⟩ := g.lower
  exact ⟨_,_,_,_,_,_,_,_,t,hu,t.orders.resolve_left (simple t hu)⟩

end J2.FiveRows
