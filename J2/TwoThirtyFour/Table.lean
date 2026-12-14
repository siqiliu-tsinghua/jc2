module

public import J2.Eightfold.Screen

/-! # Two tracks at (156,234) and no further cases through 239 -/

@[expose] public section
namespace J2.Sieve

theorem to239 : remaining 234 239 = [
    track 2 3 60 18 33 12 3 1 3 2 8 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩ [60],
    track 2 3 57 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩ [57]] := by decide +kernel

end J2.Sieve
