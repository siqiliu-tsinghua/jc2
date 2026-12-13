module

public import J2.Primitive.Horizontal

/-! # Three surviving shapes through degree 139 -/

@[expose] public section
namespace J2

set_option maxHeartbeats 2000000 in
theorem Sieve.to139 : Sieve.rigidCases 135 139 =
    [⟨45,2,3,24,9,3,1,3,2,8⟩,⟨45,2,3,33,12,3,1,3,2,8⟩,
      ⟨45,2,3,36,9,9,2,9,7,4⟩] := by decide +kernel

end J2
