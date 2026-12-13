module

public import J2.Degree174
public import J2.OneSeventyFive.Doubles
public import J2.OneSeventyFive.Power

/-! # The Jacobian conjecture through degree 179 -/

@[expose] public section
namespace J2
open Sieve

theorem Sieve.to179 : closedTracks 175 179 = [
    track 4 7 20 5 20 5 5 1 5 4 2 ⟨20,5,[]⟩ [20],
    track 5 7 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩ [20]] :=
  by decide +kernel

theorem MinBad.one_hundred_eighty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 180 ≤ Q.totalDegree := by
  apply h.skip (lo := 175) (hi := 179) h.one_hundred_seventy_five_le
  intro t ht
  rw [to179,List.mem_cons,List.mem_singleton] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact OneSeventyFive.exclude100 g.toBranch
  · exact OneSeventyFive.exclude125 g.toBranch

theorem jc2_le_179 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 179 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 180 ≤ 179 by decide) (h.one_hundred_eighty_le.trans hd)

end J2
