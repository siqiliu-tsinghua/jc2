module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 312 through 314 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners314 : cornerCases 312 314 = [
    ⟨104,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨78,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨104,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨104,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨78,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨104,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨104,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,2⟩⟩⟩,
    ⟨104,⟨2,3,⟨65,26,13,5,13,8,4⟩⟩⟩,
    ⟨104,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩,
    ⟨104,⟨2,3,⟨78,26,13,4,26,9,6⟩⟩⟩] := by
  verify_corners

end J2.Sieve
