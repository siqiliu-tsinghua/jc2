module

public import J2.Path.Crossing
public import J2.Sieve.Interval

/-! # Surviving corners for degrees 280 through 284 -/

@[expose] public section
namespace J2.Sieve

theorem corners284 : cornerCases 280 284 = [
    ⟨40,⟨5,7,⟨12,4,4,1,4,3,3⟩⟩⟩,
    ⟨40,⟨5,7,⟨28,8,4,1,4,3,3⟩⟩⟩,
    ⟨56,⟨4,5,⟨28,8,4,1,4,3,5⟩⟩⟩,
    ⟨70,⟨3,4,⟨35,15,5,2,5,3,7⟩⟩⟩,
    ⟨70,⟨3,4,⟨40,10,5,1,10,4,6⟩⟩⟩,
    ⟨56,⟨2,5,⟨40,16,3,1,8,2,13⟩⟩⟩,
    ⟨56,⟨2,5,⟨40,16,8,3,8,5,5⟩⟩⟩,
    ⟨56,⟨4,5,⟨42,14,7,2,14,5,5⟩⟩⟩,
    ⟨56,⟨2,5,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨4,5,⟨42,14,7,2,14,5,6⟩⟩⟩,
    ⟨56,⟨4,5,⟨44,12,4,1,4,3,5⟩⟩⟩,
    ⟨56,⟨3,5,⟨44,12,4,1,4,3,11⟩⟩⟩,
    ⟨70,⟨3,4,⟨45,10,5,1,5,4,9⟩⟩⟩] := by
  unfold cornerCases gdCases rigidCases gridCases
  rw [interval_eq]
  decide +kernel

end J2.Sieve
