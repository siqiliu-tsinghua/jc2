module

public import J2.OneSixtyEight.Table
public import J2.Path.Last
public import J2.OneSixtyEight.Seven
public import J2.OneSixtyEight.Triple

/-! # Only the sixfold point still needs to be considered after the first three tests -/

@[expose] public section
namespace J2.OneSixtyEight
open Sieve
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem exclude35 (h : Routed P Q H z 2 3 35 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩) : False :=
  Track.axis_excluded (t := track 2 3 35 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩ [35])
    (by decide +kernel) h

theorem finish (h : ∀ {U V F : Plane K} {a : K}, Branch U V F a 56 2 3 42 14 7 2 14 5 6 →
    False) (t : Track) (ht : t ∈ closedTracks 168 170) : t.excluded K := by
  rw [to170] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact exclude35 g
  · exact exclude40 g.toBranch
  · exact h g.toBranch
  · exact exclude44 g.toBranch

end J2.OneSixtyEight
