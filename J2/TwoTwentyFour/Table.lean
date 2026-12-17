module

public import J2.Eightfold.Screen
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The eight tracks of degree 224 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners224 : cornerCases 224 224 = [
    ⟨56,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨28,⟨3,8,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨32,⟨3,7,⟨24,8,4,1,8,3,5⟩⟩⟩,
    ⟨32,⟨2,7,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨4,7,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨32,⟨5,7,⟨24,8,4,1,8,3,6⟩⟩⟩,
    ⟨56,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨56,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨56,⟨3,4,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨3,4,⟨44,12,4,1,4,3,3⟩⟩⟩] := by
  verify_corners

theorem to224 : afterNine 224 224 = [
    track 3 8 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩ [21],
    track 3 7 24 8 24 8 4 1 8 3 5 ⟨24,8,[]⟩ [24],
    track 2 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 4 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 5 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 3 4 40 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩ [40],
    track 3 4 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 3 4 44 12 44 12 4 1 4 3 3 ⟨44,4,[]⟩ [44]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners224]
  decide +kernel

end J2.Sieve
