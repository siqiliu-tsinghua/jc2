module

public import J2.Eightfold.Screen
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The only track between degrees 220 and 223 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners223 : cornerCases 220 223 = [
    ⟨55,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩] := by
  verify_corners

theorem to223 : afterNine 220 223 = [
    track 3 4 45 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩ [45]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners223]
  decide +kernel

end J2.Sieve
