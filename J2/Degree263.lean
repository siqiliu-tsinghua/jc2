module

public import J2.Degree259
public import J2.TwoSixty.Table
public import J2.TwoSixty.First
public import J2.TwoSixty.Second

/-! # The Jacobian conjecture through degree 263 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_sixty_four_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 264 ≤ Q.totalDegree := by
  apply h.skip (lo := 260) (hi := 263) h.two_hundred_sixty_le
  apply afterNine_complete
  intro t ht
  rw [to263] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoSixty.first g.toBranch
  exact TwoSixty.second g.toBranch

theorem jc2_le_263 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 263 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 264 ≤ 263 by decide) (h.two_hundred_sixty_four_le.trans hd)

end J2
