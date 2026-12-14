module

public import J2.Degree244
public import J2.TwoFortyFive.Table
public import J2.TwoFortyFive.End

/-! # The Jacobian conjecture through degree 249 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_fifty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 250 ≤ Q.totalDegree := by
  apply h.skip (lo := 245) (hi := 249) h.two_hundred_forty_five_le
  apply afterNine_complete
  intro t ht
  rw [to249,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact TwoFortyFive.main g.toBranch

theorem jc2_le_249 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 249 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 250 ≤ 249 by decide) (h.two_hundred_fifty_le.trans hd)

end J2
