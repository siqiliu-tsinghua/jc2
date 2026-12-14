module

public import J2.Eightfold.Screen

/-! # Two tracks at degree 228 and no further cases through degree 230 -/

@[expose] public section
namespace J2.Sieve

theorem to230 : remaining 228 230 = [
    track 3 4 42 15 42 15 3 1 3 2 11 ⟨42,3,[]⟩ [42],
    track 2 3 60 16 60 16 4 1 4 3 7 ⟨60,4,[]⟩ [60]] := by decide +kernel

end J2.Sieve
