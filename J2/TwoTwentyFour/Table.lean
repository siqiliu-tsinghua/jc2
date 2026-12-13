module

public import J2.Eightfold.Screen

/-! # The eight tracks of degree 224 -/

@[expose] public section
namespace J2.Sieve

theorem to224 : afterNine 224 224 = [
    track 3 8 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩ [21],
    track 3 7 24 8 24 8 4 1 8 3 5 ⟨24,8,[]⟩ [24],
    track 2 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 4 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 5 7 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 3 4 40 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩ [40],
    track 3 4 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 3 4 44 12 44 12 4 1 4 3 3 ⟨44,4,[]⟩ [44]] := by decide +kernel

end J2.Sieve
