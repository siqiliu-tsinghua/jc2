module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The four tracks in degrees 168 through 170 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners170 : cornerCases 168 170 = [
    ⟨24,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨24,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨56,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨56,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩,
    ⟨56,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨56,⟨2,3,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩] := by
  verify_corners

theorem to170 : closedTracks 168 170 = [
    track 2 3 35 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩ [35],
    track 2 3 40 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩ [40],
    track 2 3 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 2 3 44 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩ [44]] := by
  rw [Endpoints.closedTracks_eq,corners170]
  decide +kernel

end J2.Sieve
