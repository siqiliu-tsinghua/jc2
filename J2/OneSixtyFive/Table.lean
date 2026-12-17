module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The tracks in degrees 165 through 167 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners167 : cornerCases 165 167 = [
    ⟨55,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨55,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨33,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨55,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨55,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩] := by
  verify_corners

theorem to167 : closedTracks 165 167 = [
    track 3 5 24 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩ [24],
    track 2 3 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45],
    track 2 3 45 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩ [45]] := by
  rw [Endpoints.closedTracks_eq,corners167]
  decide +kernel

end J2.Sieve
