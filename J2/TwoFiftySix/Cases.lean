module

public import J2.Path.Crossing
public import J2.Sieve.Interval
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 256 through 259 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners259 : cornerCases 256 259 = [
    ⟨64,⟨3,4,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨16,⟨11,16,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨64,⟨3,4,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨64,⟨3,4,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨64,⟨3,4,⟨48,16,4,1,16,3,12⟩⟩⟩] := by
  verify_corners

end J2.Sieve
