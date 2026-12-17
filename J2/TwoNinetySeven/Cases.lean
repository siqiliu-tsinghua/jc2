module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 295 through 299 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners299 : cornerCases 295 299 = [
    ⟨99,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨33,11,4,1,11,3,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨36,9,9,2,9,7,4⟩⟩⟩,
    ⟨99,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨99,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨99,⟨2,3,⟨72,27,3,1,9,2,24⟩⟩⟩,
    ⟨99,⟨2,3,⟨77,22,4,1,11,3,8⟩⟩⟩] := by
  verify_corners

end J2.Sieve
