module

public import J2.Eightfold.Screen
public import J2.ThreeEightyNine.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 385 through 389 -/

@[expose] public section
namespace J2.Sieve

theorem to389 : afterNine 385 389 = [
    track 4 7 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45],
    track 5 7 45 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩ [45],
    track 3 7 45 10 45 10 5 1 5 4 7 ⟨45,5,[]⟩ [45],
    track 2 5 55 22 55 22 3 1 11 2 18 ⟨55,11,[]⟩ [55],
    track 2 3 96 33 96 33 3 1 3 2 8 ⟨96,3,[]⟩ [96]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners389]
  decide +kernel

end J2.Sieve
