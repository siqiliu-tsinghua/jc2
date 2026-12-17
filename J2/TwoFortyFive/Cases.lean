module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 245 through 249 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners249 : cornerCases 245 249 = [
    ⟨49,⟨3,5,⟨42,7,7,1,7,6,2⟩⟩⟩] := by
  verify_corners

end J2.Sieve
