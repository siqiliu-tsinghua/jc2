module

public import J2.Degree199
public import J2.TwoHundred.Pairs
public import J2.TwoHundred.Seven.Terminal

/-! # The Jacobian conjecture through degree 206 -/

@[expose] public section
namespace J2
open Sieve

theorem Sieve.to206 : remaining 200 206 = [
    track 3 4 35 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ [35],
    track 3 4 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40]] := by decide +kernel

theorem MinBad.two_hundred_seven_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 207 ≤ Q.totalDegree := by
  apply h.skip (lo := 200) (hi := 206) h.two_hundred_le
  apply remaining_complete
  intro t ht
  rw [to206,List.mem_cons,List.mem_singleton] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoHundred.Seven.exclude g.toBranch
  · exact TwoHundred.exclude_six g.toBranch

theorem jc2_le_206 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 206 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 207 ≤ 206 by decide) (h.two_hundred_seven_le.trans hd)

end J2
