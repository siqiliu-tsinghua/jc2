module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 294 through 294 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners294 : cornerCases 294 294 = [
    ⟨42,⟨2,7,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨42,⟨3,7,⟨15,6,3,1,3,2,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨21,7,7,2,7,5,2⟩⟩⟩,
    ⟨42,⟨2,7,⟨35,7,7,1,14,6,4⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,7,7,1,14,6,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨35,21,7,4,7,3,5⟩⟩⟩,
    ⟨98,⟨2,3,⟨56,14,5,1,14,4,9⟩⟩⟩,
    ⟨98,⟨2,3,⟨84,14,7,1,14,6,5⟩⟩⟩] := by
  verify_corners

end J2.Sieve
