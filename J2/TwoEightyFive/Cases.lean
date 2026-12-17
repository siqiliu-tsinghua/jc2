module

public import J2.Path.Crossing
public import J2.Sieve.Interval
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 285 through 287 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners287 : cornerCases 285 287 = [
    ⟨95,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩⟩,
    ⟨95,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩⟩,
    ⟨57,⟨3,5,⟨24,9,3,1,3,2,7⟩⟩⟩,
    ⟨57,⟨3,5,⟨30,12,3,1,6,2,10⟩⟩⟩,
    ⟨57,⟨3,5,⟨33,12,3,1,3,2,7⟩⟩⟩,
    ⟨95,⟨2,3,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨57,⟨3,5,⟨42,15,3,1,3,2,7⟩⟩⟩,
    ⟨57,⟨4,5,⟨42,15,3,1,3,2,14⟩⟩⟩,
    ⟨95,⟨2,3,⟨45,10,5,1,5,4,2⟩⟩⟩,
    ⟨95,⟨2,3,⟨45,10,5,1,5,4,3⟩⟩⟩,
    ⟨95,⟨2,3,⟨45,15,4,1,15,3,11⟩⟩⟩,
    ⟨95,⟨2,3,⟨76,19,5,1,19,4,8⟩⟩⟩] := by
  verify_corners

end J2.Sieve
