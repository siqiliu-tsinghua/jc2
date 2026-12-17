module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # The two heavy horizontal places through degree 191 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners191 : cornerCases 189 191 = [
    ⟨63,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨63,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨63,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩] := by
  verify_corners

theorem to191 : closedTracks 189 191 =
    [track 2 3 54 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩ [24,24,3,3]] := by
  rw [Endpoints.closedTracks_eq,corners191]
  decide +kernel

end J2.Sieve
