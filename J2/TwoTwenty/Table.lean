module

public import J2.Eightfold.Screen

/-! # The only track between degrees 220 and 223 -/

@[expose] public section
namespace J2.Sieve

theorem to223 : afterNine 220 223 = [
    track 3 4 45 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩ [45]] := by decide +kernel

end J2.Sieve
