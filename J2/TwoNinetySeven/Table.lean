module

public import J2.Eightfold.Screen
public import J2.TwoNinetySeven.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 295 through 299 -/

@[expose] public section
namespace J2.Sieve

theorem to299 : afterNine 295 299 = [
    track 2 3 81 18 33 12 3 1 3 2 8 ⟨81,9,[(⟨81,18,8,1,9⟩,[6])]⟩ [81],
    track 2 3 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩ [72],
    track 2 3 77 22 77 22 4 1 11 3 8 ⟨77,11,[]⟩ [77]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners299]
  decide +kernel

end J2.Sieve
