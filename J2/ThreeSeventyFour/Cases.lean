module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 370 through 374 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners374 : cornerCases 370 374 = [
    ⟨124,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨93,⟨3,4,⟨42,15,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨51,18,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨60,16,4,1,4,3,7⟩⟩⟩,
    ⟨93,⟨3,4,⟨60,21,3,1,3,2,11⟩⟩⟩,
    ⟨93,⟨3,4,⟨69,24,3,1,3,2,11⟩⟩⟩,
    ⟨124,⟨2,3,⟨76,20,4,1,4,3,7⟩⟩⟩,
    ⟨124,⟨2,3,⟨76,28,3,1,8,2,23⟩⟩⟩,
    ⟨124,⟨2,3,⟨93,31,4,1,31,3,23⟩⟩⟩] := by
  verify_corners

end J2.Sieve
