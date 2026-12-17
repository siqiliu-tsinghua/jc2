module

public import J2.Eightfold.Screen
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # Two tracks at degree 228 and no further cases through degree 230 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners230 : cornerCases 228 230 = [
    ⟨76,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨57,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨76,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨57,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨76,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨76,⟨2,3,⟨57,19,4,1,19,3,14⟩⟩⟩,
    ⟨76,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩] := by
  verify_corners

theorem to230 : remaining 228 230 = [
    track 3 4 42 15 42 15 3 1 3 2 11 ⟨42,3,[]⟩ [42],
    track 2 3 60 16 60 16 4 1 4 3 7 ⟨60,4,[]⟩ [60]] := by
  unfold remaining
  rw [Endpoints.closedTracks_eq,corners230]
  decide +kernel

end J2.Sieve
