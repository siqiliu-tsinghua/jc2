module

public import J2.Degree294
public import J2.TwoNinetySeven.Table
public import J2.TwoNinetySeven.First
public import J2.EightCycles.End
public import J2.TwoEights.End

/-! # The Jacobian conjecture through degree 299 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 300 ≤ Q.totalDegree := by
  apply h.skip (lo := 295) (hi := 299) h.two_hundred_ninety_five_le
  apply afterNine_complete
  intro t ht
  rw [to299] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoNinetySeven.first g
  · exact EightCycles.second g
  exact TwoEights.third g

theorem jc2_le_299 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 299 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 300 ≤ 299 by decide) (h.three_hundred_le.trans hd)

end J2
