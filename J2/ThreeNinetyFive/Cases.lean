module

public import J2.Sieve.Blocks
import J2.Sieve.CornerCheck

/-! # Surviving corners for degrees 392 through 395 -/

@[expose] public section
namespace J2.Sieve

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem corners395 : cornerCases 392 395 = [
    ⟨56,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨28,⟨5,14,⟨21,7,7,2,7,5,3⟩⟩⟩,
    ⟨56,⟨5,7,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨56,⟨2,7,⟨35,21,7,4,7,3,4⟩⟩⟩,
    ⟨56,⟨2,7,⟨40,16,3,1,8,2,11⟩⟩⟩,
    ⟨56,⟨5,7,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨49,⟨5,8,⟨42,7,7,1,7,6,2⟩⟩⟩,
    ⟨49,⟨7,8,⟨42,7,7,1,7,6,3⟩⟩⟩,
    ⟨56,⟨5,7,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨6,7,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨5,7,⟨44,12,4,1,4,3,3⟩⟩⟩,
    ⟨98,⟨3,4,⟨84,14,7,1,14,6,4⟩⟩⟩,
    ⟨98,⟨3,4,⟨84,14,7,1,14,6,8⟩⟩⟩,
    ⟨98,⟨3,4,⟨84,14,7,1,14,6,10⟩⟩⟩,
    ⟨98,⟨3,4,⟨84,14,7,1,14,6,12⟩⟩⟩] := by
  verify_corners

end J2.Sieve
