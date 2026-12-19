module

public import J2.Eightfold.Screen
public import J2.FourOhFour.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 401 through 404 -/

@[expose] public section
namespace J2.Sieve

theorem to404 : afterNine 401 404 = [] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners404]
  decide +kernel

end J2.Sieve
