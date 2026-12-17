module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 250 through 251 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners251 : cornerCases 250 251 = [
    ⟨50,⟨2,5,⟨35,15,5,2,5,3,3⟩⟩⟩,
    ⟨50,⟨4,5,⟨35,15,5,2,5,3,4⟩⟩⟩,
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨50,⟨2,5,⟨40,10,5,1,10,4,8⟩⟩⟩,
    ⟨50,⟨4,5,⟨40,10,5,1,10,4,8⟩⟩⟩] := by
  verify_corners

end J2.Sieve
