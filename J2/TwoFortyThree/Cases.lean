module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 243 through 244 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners244 : cornerCases 243 244 = [
    ⟨81,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨81,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩] := by
  verify_corners

end J2.Sieve
