module

public import J2.Eightfold.Screen
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # Two tracks at (156,234) and no further cases through 239 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners239 : cornerCases 234 239 = [
    ⟨78,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨78,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨78,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨78,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩] := by
  verify_corners

theorem to239 : remaining 234 239 = [
    track 2 3 60 18 33 12 3 1 3 2 8 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩ [60],
    track 2 3 57 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩ [57]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners239]
  decide +kernel

end J2.Sieve
