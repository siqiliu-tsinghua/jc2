module

public import J2.Degree209
public import J2.TwoTen.Triple
public import J2.TwoTen.Nine.Column
public import J2.TwoTen.Ten.End
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The Jacobian conjecture through degree 215 -/

@[expose] public section
namespace J2
open Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners215 : cornerCases 210 215 = [
    ⟨30,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨30,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨70,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨70,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨70,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨42,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩,
    ⟨42,⟨2,5,⟨35,7,7,1,14,6,3⟩⟩⟩,
    ⟨70,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨70,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨70,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨70,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩] := by
  verify_corners

theorem Sieve.to215 : remaining 210 215 = [
    track 3 5 30 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30],
    track 2 5 35 7 35 7 7 1 14 6 3 ⟨35,7,[]⟩ [35],
    track 2 3 56 14 56 14 5 1 14 4 9 ⟨56,7,[]⟩ [56]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners215]
  decide +kernel

theorem MinBad.two_hundred_sixteen_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 216 ≤ Q.totalDegree := by
  apply h.skip (lo := 210) (hi := 215) h.two_hundred_ten_le
  apply remaining_complete
  intro t ht
  rw [to215,List.mem_cons,List.mem_cons,List.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoTen.Ten.exclude g.toBranch
  · exact TwoTen.Triple.exclude g.toBranch
  · exact TwoTen.Nine.exclude g.toBranch

theorem jc2_le_215 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 215 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 216 ≤ 215 by decide) (h.two_hundred_sixteen_le.trans hd)

end J2
