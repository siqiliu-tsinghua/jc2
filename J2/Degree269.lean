module

public import J2.Degree263
public import J2.TwoSixty.Table
public import J2.TwoSixty.Third
public import J2.TwoSixty.Fourth

/-! # The Jacobian conjecture through degree 269 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_seventy_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 270 ≤ Q.totalDegree := by
  apply h.skip (lo := 264) (hi := 269) h.two_hundred_sixty_four_le
  apply afterNine_complete
  intro t ht
  rw [to269] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoSixty.third g.toBranch
  exact TwoSixty.fourth g

theorem jc2_le_269 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 269 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 270 ≤ 269 by decide) (h.two_hundred_seventy_le.trans hd)

end J2
