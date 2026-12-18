module

public import J2.Integral364.Energy

/-! # Three coefficients through weight nineteen in the centered family -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

namespace Energy

def low0 (a d t : K) := -a^5*d^4 + a^5*d^3*t^2 + 3*a^4*d^4*t - 3*a^4*d^3*t^3 + a^3*d^5 + 92*a^3*d^4*t^2 - 85*a^3*d^3*t^4 - 99*a^2*d^5*t + 76*a^2*d^4*t^3 - a^2*d^3*t^5 - 69*a*d^5*t^2 + 93*a*d^4*t^4 + 88*d^6*t - 97*d^5*t^3 + d^4*t^5

def low1 (a d t : K) := 2*a^5*d^3*t - 3*a^5*d^2*t^3 - 7*a^4*d^4 + 2*a^4*d^3*t^2 + 6*a^4*d^2*t^4 - 129*a^3*d^4*t + 198*a^3*d^3*t^3 - 3*a^3*d^2*t^5 + 6*a^2*d^5 + 102*a^2*d^4*t^2 + 58*a^2*d^3*t^4 - 533*a*d^4*t^3 + 4*a*d^3*t^5 + 258*d^5*t^2 + 39*d^4*t^4

def low2 (a d t : K) := -3*a^5*d^3 + 3*a^5*d^2*t^2 + 3*a^5*d*t^4 + 15*a^4*d^3*t - 18*a^4*d^2*t^3 - 3*a^4*d*t^5 - 15*a^3*d^4 - 54*a^3*d^3*t^2 - 27*a^3*d^2*t^4 - 366*a^2*d^4*t + 18*a^2*d^3*t^3 + 6*a^2*d^2*t^5 + 12*a*d^5 + 537*a*d^4*t^2 + 72*a*d^3*t^4 + 132*d^5*t - 312*d^4*t^3

def low3 (a d t : K) := 3*a^5*d^2*t - 8*a^5*d*t^3 - a^5*t^5 - 18*a^4*d^3 + 15*a^4*d^2*t^2 + 12*a^4*d*t^4 - 35*a^3*d^3*t + 38*a^3*d^2*t^3 + 4*a^3*d*t^5 - 5*a^2*d^4 + 17*a^2*d^3*t^2 + 27*a^2*d^2*t^4 - 282*a*d^4*t - 459*a*d^3*t^3 + 8*d^5 + 679*d^4*t^2 - 3*d^3*t^4

def low4 (a d t : K) := -3*a^5*d^2 + 6*a^5*d*t^2 + 4*a^5*t^4 + 12*a^4*d^2*t - 26*a^4*d*t^3 + a^4*t^5 - 36*a^3*d^3 + 15*a^3*d^2*t^2 - 6*a^3*d*t^4 - 176*a^2*d^3*t - 18*a^2*d^2*t^3 + 16*a*d^4 + 409*a*d^3*t^2 - 9*a*d^2*t^4 - 48*d^4*t - 81*d^3*t^3

def low5 (a d t : K) := -6*a^5*t^3 - 15*a^4*d^2 + 24*a^4*d*t^2 - 3*a^3*d^2*t - 9*a^3*d*t^3 - 24*a^2*d^3 + 42*a^2*d^2*t^2 - 9*a^2*d*t^4 - 198*a*d^3*t - 72*a*d^2*t^3 + 12*d^4 + 336*d^3*t^2

def low6 (a d t : K) := -a^5*d + 4*a^5*t^2 - 3*a^4*d*t - 6*a^4*t^3 - 26*a^3*d^2 + 26*a^3*d*t^2 - 3*a^3*t^4 - 51*a^2*d^2*t + 12*a^2*d*t^3 + 3*a*d^3 + 87*a*d^2*t^2 - 71*d^3*t + 3*d^2*t^3

def low7 (a d t : K) := -a^5*t - 4*a^4*d + 8*a^4*t^2 - 9*a^3*d*t + 3*a^3*t^3 - 18*a^2*d^2 + 9*a^2*d*t^2 - 63*a*d^2*t + 6*a*d*t^3 + 6*d^3 + 45*d^2*t^2

def lowPart (a d t : K) : K[X] :=
  C (low0 a d t)*X^0 +
  C (low1 a d t)*X^1 +
  C (low2 a d t)*X^2 +
  C (low3 a d t)*X^3 +
  C (low4 a d t)*X^4 +
  C (low5 a d t)*X^5 +
  C (low6 a d t)*X^6 +
  C (low7 a d t)*X^7

def z8 (a d t : K) := -3*a^4*t - 6*a^3*d + 3*a^3*t^2 - 12*a^2*d*t + 3*a^2*t^3 - 3*a*d^2 - 24*d^2*t
def z9 (a d t : K) := -3*a^3*t - 4*a^2*d - 2*a^2*t^2 - 9*a*d*t + d^2 - d*t^2
def z10 (a d t : K) := -a^2*t - a*d - a*t^2 - 3*d*t

theorem low_degree (a d t : K) : (lowPart a d t).natDegree ≤ 7 := by
  unfold lowPart
  compute_degree

set_option maxHeartbeats 4500000 in
theorem identity (a d t : K) :
    let b := 2*d-a*t
    let c := d*(a-t)
    let k := 18*d^2*t
    let m := 2*k*d
    upperRows (cube a b c) (tail a b c k 0 m (a*m) (m*(b-d))) (small k 0 m) =
      C (629856*d^6*t^2)*(C (z10 a d t)*X^10+C (z9 a d t)*X^9+C (z8 a d t)*X^8+
        lowPart a d t) := by
  simp only [upperRows,cube,tail,quad,small,lowPart,low0,low1,low2,low3,low4,low5,low6,low7,z10,z9,z8,
    map_add,map_sub,map_mul,map_pow,map_zero,map_neg,map_ofNat]
  ring

end Energy

end J2.Integral364
