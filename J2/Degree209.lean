module

public import J2.Degree206
public import J2.Eightfold.Full
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The Jacobian conjecture through degree 209 -/

@[expose] public section
namespace J2
open Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners209 : cornerCases 207 209 = [
    ⟨52,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨9,13,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨69,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨69,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨69,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨69,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩] := by
  verify_corners

theorem Sieve.to209 : remaining 207 209 = [
    track 2 3 51 18 51 18 3 1 3 2 8 ⟨51,3,[]⟩ [51]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners209]
  decide +kernel

theorem MinBad.two_hundred_ten_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 210 ≤ Q.totalDegree := by
  apply h.skip (lo := 207) (hi := 209) h.two_hundred_seven_le
  apply remaining_complete
  intro t ht
  rw [to209,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact Eightfold.exclude207 g.toBranch

theorem jc2_le_209 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 209 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 210 ≤ 209 by decide) (h.two_hundred_ten_le.trans hd)

end J2
