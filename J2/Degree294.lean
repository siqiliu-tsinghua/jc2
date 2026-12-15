module

public import J2.Degree293
public import J2.TwoNinetyFour.First
public import J2.TwoNinetyFour.Second

/-! # The Jacobian conjecture through degree 294 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_ninety_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 295 ≤ Q.totalDegree := by
  apply h.skip (lo := 294) (hi := 294) h.two_hundred_ninety_four_le
  apply afterNine_complete
  intro t ht
  rw [to294] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoNinetyFour.first g.toBranch
  exact TwoNinetyFour.second g

theorem jc2_le_294 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 294 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 295 ≤ 294 by decide) (h.two_hundred_ninety_five_le.trans hd)

end J2
