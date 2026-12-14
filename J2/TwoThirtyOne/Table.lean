module

public import J2.Eightfold.Screen

/-! # Three tracks at degree 231, with no further cases through 233 -/

@[expose] public section
namespace J2.Sieve

theorem to233 : remaining 231 233 = [
    track 3 11 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩ [15],
    track 2 7 24 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩ [24],
    track 3 7 24 9 24 9 3 1 3 2 5 ⟨24,3,[]⟩ [24]] := by decide +kernel

end J2.Sieve
