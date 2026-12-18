module

public import J2.Eightfold.Screen
public import J2.ThreeEightyThree.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 380 through 383 -/

@[expose] public section
namespace J2.Sieve

theorem to383 : afterNine 380 383 = [
    track 3 5 57 19 57 19 7 2 19 5 8 ⟨57,19,[]⟩ [57],
    track 2 5 57 19 57 19 19 6 19 13 3 ⟨57,19,[]⟩ [57],
    track 4 5 60 16 60 16 4 1 4 3 5 ⟨60,4,[]⟩ [60],
    track 3 5 60 16 60 16 4 1 4 3 11 ⟨60,4,[]⟩ [60]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners383]
  decide +kernel

end J2.Sieve
