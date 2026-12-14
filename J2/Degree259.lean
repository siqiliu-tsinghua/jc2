module

public import J2.Degree255
public import J2.TwoFiftySix.Table
public import J2.TwoFiftySix.First
public import J2.TwoFiftySix.Second

/-! # The Jacobian conjecture through degree 259 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_sixty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 260 ≤ Q.totalDegree := by
  apply h.skip (lo := 256) (hi := 259) h.two_hundred_fifty_six_le
  apply afterNine_complete
  intro t ht
  rw [to259] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoFiftySix.first g
  exact TwoFiftySix.second g.toBranch

theorem jc2_le_259 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 259 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 260 ≤ 259 by decide) (h.two_hundred_sixty_le.trans hd)

end J2
