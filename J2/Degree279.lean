module

public import J2.Degree278
public import J2.TwoSeventyNine.Table
public import J2.EightLight.End

/-! # The Jacobian conjecture through degree 279 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_eighty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 280 ≤ Q.totalDegree := by
  apply h.skip (lo := 279) (hi := 279) h.two_hundred_seventy_nine_le
  apply afterNine_complete
  intro t ht
  rw [to279,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact EightLight.first g.toBranch

theorem jc2_le_279 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 279 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 280 ≤ 279 by decide) (h.two_hundred_eighty_le.trans hd)

end J2
