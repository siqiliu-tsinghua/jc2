module

public import J2.Path.Sieve
import J2.Sieve.CornerCheck
import J2.Sieve.Endpoints

/-! # Two remaining tracks through degree 164 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false in
set_option maxHeartbeats 1800000 in
private theorem corners164 : cornerCases 160 164 = [
    ⟨40,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨7,10,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨54,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨40,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩] := by
  verify_corners

theorem to164 : closedTracks 160 164 = [
    track 7 10 12 4 12 4 4 1 4 3 3 ⟨12,4,[]⟩ [12],
    track 2 3 42 12 24 9 3 1 3 2 8 ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩ [42]] := by
  rw [Endpoints.closedTracks_eq,corners164]
  decide +kernel

end J2.Sieve
