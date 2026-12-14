module

public import J2.Eightfold.Screen

/-! # The single double-root track through degree 249 -/

@[expose] public section
namespace J2.Sieve

theorem to249 : afterNine 245 249 = [
    track 3 5 42 7 42 7 7 1 7 6 2 ⟨42,7,[]⟩ [42]] := by decide +kernel

end J2.Sieve
