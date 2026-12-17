module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # All six tracks from 192 to 195 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners195 : cornerCases 192 195 = [
    ⟨48,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨65,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨65,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨48,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨64,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨48,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨64,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨64,⟨2,3,⟨48,16,4,1,16,3,12⟩⟩⟩,
    ⟨64,⟨2,3,⟨48,16,16,5,16,11,2⟩⟩⟩,
    ⟨64,⟨2,3,⟨56,8,8,1,8,7,2⟩⟩⟩] := by
  verify_corners

theorem to195 : closedTracks 192 195 = [
    track 3 4 40 8 12 4 4 1 4 3 3 ⟨40,8,[(⟨40,8,7,1,8⟩,[4])]⟩ [40],
    track 2 3 56 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩ [28,28],
    track 3 4 36 12 33 12 3 1 3 2 11 ⟨33,3,[]⟩ [33,3],
    track 2 3 48 16 48 16 4 1 16 3 12 ⟨48,16,[]⟩ [48],
    track 2 3 48 16 48 16 16 5 16 11 2 ⟨48,16,[]⟩ [48],
    track 2 3 56 8 56 8 8 1 8 7 2 ⟨56,8,[]⟩ [56]] := by
  rw [Endpoints.closedTracks_eq,corners195]
  decide +kernel

end J2.Sieve
