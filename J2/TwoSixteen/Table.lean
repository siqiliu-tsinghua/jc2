module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # All seven tracks from 216 to 219 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners219 : cornerCases 216 219 = [
    ⟨72,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨72,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨72,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨72,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨72,⟨2,3,⟨56,16,4,1,8,3,8⟩⟩⟩,
    ⟨72,⟨2,3,⟨60,12,6,1,12,5,6⟩⟩⟩] := by
  verify_corners

theorem to219 : closedTracks 216 219 = [
    track 2 3 63 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩ [24,24,3,3,3,3,3],
    track 2 3 54 18 33 12 3 1 3 2 8 ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩ [54],
    track 2 3 54 18 42 15 3 1 3 2 8 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54],
    track 2 3 60 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩ [44,4,4,4,4],
    track 2 3 54 18 51 18 3 1 3 2 8 ⟨51,3,[]⟩ [51,3],
    track 2 3 56 16 56 16 4 1 8 3 8 ⟨56,8,[]⟩ [56],
    track 2 3 60 12 60 12 6 1 12 5 6 ⟨60,12,[]⟩ [60]] := by
  rw [Endpoints.closedTracks_eq,corners219]
  decide +kernel

end J2.Sieve
