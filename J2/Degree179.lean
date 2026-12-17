module

public import J2.Degree174
public import J2.OneSeventyFive.Doubles
public import J2.OneSeventyFive.Power
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The Jacobian conjecture through degree 179 -/

@[expose] public section
namespace J2
open Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners179 : cornerCases 175 179 = [
    ⟨44,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨25,⟨4,7,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨25,⟨5,7,⟨20,5,5,1,5,4,3⟩⟩⟩] := by
  verify_corners

theorem Sieve.to179 : closedTracks 175 179 = [
    track 4 7 20 5 20 5 5 1 5 4 2 ⟨20,5,[]⟩ [20],
    track 5 7 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩ [20]] := by
  rw [Endpoints.closedTracks_eq,corners179]
  decide +kernel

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
