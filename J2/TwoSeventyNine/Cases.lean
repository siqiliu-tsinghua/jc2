module

public import J2.Path.Crossing
public import J2.Sieve.Interval

/-! # Surviving corners for degrees 279 through 279 -/

@[expose] public section
namespace J2.Sieve

theorem corners279 : cornerCases 279 279 = [
    ⟨93,⟨2,3,⟨24,9,3,1,3,2,8⟩⟩⟩,
    ⟨93,⟨2,3,⟨33,12,3,1,3,2,8⟩⟩⟩,
    ⟨93,⟨2,3,⟨42,15,3,1,3,2,8⟩⟩⟩,
    ⟨93,⟨2,3,⟨51,18,3,1,3,2,8⟩⟩⟩,
    ⟨93,⟨2,3,⟨57,21,3,1,6,2,17⟩⟩⟩,
    ⟨93,⟨2,3,⟨60,21,3,1,3,2,8⟩⟩⟩,
    ⟨93,⟨2,3,⟨69,24,3,1,3,2,8⟩⟩⟩] := by
  unfold cornerCases gdCases rigidCases gridCases
  rw [interval_eq]
  decide +kernel

end J2.Sieve
