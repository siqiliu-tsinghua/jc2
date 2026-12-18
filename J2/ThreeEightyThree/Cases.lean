module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 380 through 383 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners383 : cornerCases 380 383 = [
    ⟨76,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩,
    ⟨95,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩,
    ⟨76,⟨3,5,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨95,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨76,⟨2,5,⟨40,16,3,1,8,2,13⟩⟩⟩,
    ⟨76,⟨4,5,⟨44,12,4,1,4,3,5⟩⟩⟩,
    ⟨76,⟨3,5,⟨44,12,4,1,4,3,11⟩⟩⟩,
    ⟨95,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩,
    ⟨76,⟨3,5,⟨57,19,7,2,19,5,8⟩⟩⟩,
    ⟨76,⟨2,5,⟨57,19,19,6,19,13,3⟩⟩⟩,
    ⟨76,⟨4,5,⟨60,16,4,1,4,3,5⟩⟩⟩,
    ⟨76,⟨3,5,⟨60,16,4,1,4,3,11⟩⟩⟩] := by
  verify_corners

end J2.Sieve
