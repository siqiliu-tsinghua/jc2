module

public import J2.Eight351.Dilate

/-! # Resultants of the last rows at the prime seventeen -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

namespace Small
open Eightfold.Mother TripleClock
variable {K : Type*} [Field K] [CharP K 17] {M R : K[X]} {k l a t d : K}

def avoid (t : K) : Prop := t^6 + 2*t^4 + 2*t^2 + 1 = 0

theorem ratio (hk : label k) (hl : label l) (he : k*t^2+l = 0) : avoid t := by
  unfold label at hk hl
  unfold avoid
  grind only

theorem short (h : avoid t)
    (eq : -4*t^7-t^6+4*t^5+5*t^4+5*t^3+4*t^2-t-4 = 0) : False := by
  unfold avoid at h
  grind only

theorem long (h : avoid t)
    (e : -7*a^4-2*a^3-8*a^2*t-5*a^2-a*t-5*a-3*t^2+8*t+1 = 0)
    (g : 7*a^4-4*a^3*t+2*a^3-7*a^2*t+5*a^2+4*a*t^2-a*t+5*a+7*t^2-2*t-5 = 0) : False := by
  unfold avoid at h
  grind only

end Small

end J2.Eight360
