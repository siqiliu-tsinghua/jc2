module

public import J2.Degree242
public import J2.TwoFortyThree.Table
public import J2.TwoFortyThree.Bridge
public import J2.TwoFortyThree.Double

/-! # The Jacobian conjecture through degree 244 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_forty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 245 ≤ Q.totalDegree := by
  apply h.skip (lo := 243) (hi := 244) h.two_hundred_forty_three_le
  apply afterNine_complete
  intro t ht
  rw [to244] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoFortyThree.first g
  exact TwoFortyThree.second g.toBranch

theorem jc2_le_244 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 244 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 245 ≤ 244 by decide) (h.two_hundred_forty_five_le.trans hd)

end J2
