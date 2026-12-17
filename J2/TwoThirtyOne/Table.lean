module

public import J2.Eightfold.Screen
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # Three tracks at degree 231, with no further cases through 233 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners233 : cornerCases 231 233 = [
    ⟨33,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨21,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨33,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨77,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨33,⟨2,7,⟨24,9,3,1,3,2,4⟩⟩⟩,
    ⟨33,⟨3,7,⟨24,9,3,1,3,2,5⟩⟩⟩,
    ⟨77,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩] := by
  verify_corners

theorem to233 : remaining 231 233 = [
    track 3 11 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩ [15],
    track 2 7 24 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩ [24],
    track 3 7 24 9 24 9 3 1 3 2 5 ⟨24,3,[]⟩ [24]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners233]
  decide +kernel

end J2.Sieve
