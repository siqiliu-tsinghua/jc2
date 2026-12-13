module

public import J2.Eightfold.Screen

/-! # Ten tracks at degree 225 and no further cases through degree 227 -/

@[expose] public section
namespace J2.Sieve

theorem to227 : remaining 225 227 = [
    track 5 9 20 5 20 5 5 1 5 4 4 ⟨20,5,[]⟩ [20],
    track 3 5 33 12 33 12 3 1 3 2 7 ⟨33,3,[]⟩ [33],
    track 3 5 36 9 36 9 9 2 9 7 2 ⟨36,9,[]⟩ [36],
    track 2 5 36 9 36 9 9 2 9 7 3 ⟨36,9,[]⟩ [36],
    track 2 3 60 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42,6,6,6],
    track 2 3 60 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42,9,6,3],
    track 2 3 60 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42,9,9],
    track 2 3 60 15 45 15 4 1 15 3 11 ⟨45,5,[]⟩ [45,5,5,5],
    track 2 3 60 15 60 15 5 1 15 4 6 ⟨60,15,[]⟩ [60],
    track 2 3 60 15 60 15 5 1 15 4 12 ⟨60,15,[]⟩ [60]] := by decide +kernel

end J2.Sieve
