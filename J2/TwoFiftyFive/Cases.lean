module

public import J2.Path.Crossing
public import J2.Sieve.Interval
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 255 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners255 : cornerCases 255 255 = [
    ⟨85,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨85,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨51,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨85,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨85,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨85,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨85,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩,
    ⟨85,⟨2,3,⟨60,25,5,2,5,3,9⟩⟩⟩,
    ⟨85,⟨2,3,⟨65,20,4,1,15,3,11⟩⟩⟩,
    ⟨85,⟨2,3,⟨68,17,17,4,17,13,2⟩⟩⟩,
    ⟨85,⟨2,3,⟨70,15,5,1,5,4,2⟩⟩⟩,
    ⟨85,⟨2,3,⟨70,15,5,1,5,4,3⟩⟩⟩] := by
  verify_corners

end J2.Sieve
