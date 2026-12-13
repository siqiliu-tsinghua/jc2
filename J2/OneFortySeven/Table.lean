module

public import J2.Path.Apply

/-! # The three tracks of degree 147 -/

@[expose] public section
namespace J2.Sieve

theorem to149 : closedTracks 147 149 = [
    track 2 7 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩ [15],
    track 3 7 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩ [15],
    track 2 3 42 7 42 7 7 1 7 6 6 ⟨42,7,[]⟩ [42]] := by decide +kernel

end J2.Sieve
