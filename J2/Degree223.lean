module

public import J2.Degree219
public import J2.TwoTwenty.Table
public import J2.TwoTwenty.End

/-! # The Jacobian conjecture through degree 223 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_twenty_four_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 224 ≤ Q.totalDegree := by
  apply h.skip (lo := 220) (hi := 223) h.two_hundred_twenty_le
  apply afterNine_complete
  rw [to223]
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  intro P Q H z g
  exact TwoTwenty.exclude g.toBranch

theorem jc2_le_223 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 223 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 224 ≤ 223 by decide) (h.two_hundred_twenty_four_le.trans hd)

end J2
