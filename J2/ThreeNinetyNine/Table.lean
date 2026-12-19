module

public import J2.Eightfold.Screen
public import J2.ThreeNinetyNine.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degree 399 -/

@[expose] public section
namespace J2.Sieve

theorem to399 : afterNine 399 399 = [
    track 5 19 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩ [15],
    track 2 7 42 15 42 15 3 1 3 2 4 ⟨42,3,[]⟩ [42],
    track 3 7 42 15 42 15 3 1 3 2 5 ⟨42,3,[]⟩ [42],
    track 5 7 42 15 42 15 3 1 3 2 10 ⟨42,3,[]⟩ [42],
    track 2 3 84 49 84 49 7 4 7 3 5 ⟨84,7,[]⟩ [84]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners399]
  decide +kernel

end J2.Sieve
