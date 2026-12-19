module

public import J2.Eightfold.Screen
public import J2.ThreeNinetyFive.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 392 through 395 -/

@[expose] public section
namespace J2.Sieve

theorem to395 : afterNine 392 395 = [
    track 5 14 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩ [21],
    track 2 7 40 16 40 16 3 1 8 2 11 ⟨40,4,[]⟩ [40],
    track 5 7 40 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩ [40],
    track 5 8 42 7 42 7 7 1 7 6 2 ⟨42,7,[]⟩ [42],
    track 7 8 42 7 42 7 7 1 7 6 3 ⟨42,7,[]⟩ [42],
    track 5 7 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 6 7 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 5 7 44 12 44 12 4 1 4 3 3 ⟨44,4,[]⟩ [44],
    track 3 4 84 14 84 14 7 1 14 6 4 ⟨84,7,[]⟩ [84],
    track 3 4 84 14 84 14 7 1 14 6 8 ⟨84,7,[]⟩ [84],
    track 3 4 84 14 84 14 7 1 14 6 10 ⟨84,7,[]⟩ [84],
    track 3 4 84 14 84 14 7 1 14 6 12 ⟨84,7,[]⟩ [84]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners395]
  decide +kernel

end J2.Sieve
