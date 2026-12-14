module

public import J2.Path.Crossing
public import J2.Sieve.Interval

/-! # Surviving corners for degrees 260 through 269 -/

@[expose] public section
namespace J2.Sieve

theorem corners263 : cornerCases 260 263 = [
    ⟨87,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨87,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨52,⟨3,5,⟨39,13,13,4,13,9,2⟩⟩⟩,
    ⟨87,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨87,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨65,⟨3,4,⟨52,13,13,3,13,10,4⟩⟩⟩] := by
  unfold cornerCases gdCases rigidCases gridCases
  rw [interval_eq]
  decide +kernel

theorem corners269 : cornerCases 264 269 = [
    ⟨24,⟨3,11,⟨15,6,3,1,3,2,4⟩⟩⟩,
    ⟨88,⟨2,3,⟨28,8,4,1,4,3,7⟩⟩⟩,
    ⟨66,⟨3,4,⟨33,12,3,1,3,2,11⟩⟩⟩,
    ⟨88,⟨2,3,⟨36,12,4,1,12,3,9⟩⟩⟩,
    ⟨88,⟨2,3,⟨40,16,8,3,8,5,3⟩⟩⟩,
    ⟨88,⟨2,3,⟨44,12,4,1,4,3,7⟩⟩⟩,
    ⟨66,⟨3,4,⟨55,11,11,2,11,9,5⟩⟩⟩,
    ⟨88,⟨2,3,⟨56,32,2,1,8,1,28⟩⟩⟩] := by
  unfold cornerCases gdCases rigidCases gridCases
  rw [interval_eq]
  decide +kernel

end J2.Sieve
