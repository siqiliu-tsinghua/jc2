module

public import J2.Degree329
public import J2.ThreeThirtyFive.Table
public import J2.ThreeThirtyFive.Ten
public import J2.FourteenSix.Finish
public import J2.ThreeThirtyFive.Triples
public import J2.TwinQuint.Finish
public import J2.ThreeThirtyFive.Eleven
public import J2.ThreeSixes.Finish
public import J2.Fourteen23.Finish

/-! # The Jacobian conjecture through degree 335 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_thirty_six_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 336 ≤ Q.totalDegree := by
  apply h.skip (lo := 330) (hi := 335) h.three_hundred_thirty_le
  apply afterNine_complete
  intro t ht
  rw [to335] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeThirtyFive.ten g
  · exact FourteenSix.branch g.toBranch
  · exact ThreeThirtyFive.triples g
  · exact TwinQuint.branch g.toBranch
  · exact ThreeThirtyFive.eleven g
  · exact ThreeSixes.branch g.toBranch
  exact Fourteen23.branch g.toBranch

theorem jc2_le_335 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 335 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 336 ≤ 335 by decide) (h.three_hundred_thirty_six_le.trans hd)

end J2
