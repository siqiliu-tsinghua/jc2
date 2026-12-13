module

public import J2.QuadraticCubic.End
public import J2.OneFortySeven.SquareZero.End
public import J2.OneFortySeven.Square.End
public import J2.OneFortySeven.CubeZero.End
public import J2.OneFortySeven.Cube.End

/-! # Closing all tracks at degree 147 -/

@[expose] public section
namespace J2.OneFortySeven
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exclude (t : Track) (ht : t ∈ closedTracks 147 149) : t.excluded K := by
  rw [to149] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z h
  · exact exclude_pair (r := 2) (.inl rfl) SquareZero.impossible Square.impossible h
  · exact exclude_pair (r := 3) (.inr rfl) CubeZero.impossible Cube.impossible h
  · exact QuadraticCubic.exclude98 h.toBranch

end J2.OneFortySeven
