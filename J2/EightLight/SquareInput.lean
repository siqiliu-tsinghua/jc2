module

public import J2.EightLight.Rows
public import J2.Check.Projective
public import J2.Check.Lanes.Power

/-! # Weighted clock for the product of two quartics -/

@[expose] public section
noncomputable section
namespace J2.EightLight.Quartic
open Check

/-- The variables are the homogenizer, the four nonconstant coefficients of
the mean quartic, the middle coefficient of its product, and the six
nonconstant coefficients of the auxiliary polynomial. -/
def slots := [2,3,5,7,11,13,17,19,23,29,31,41]

def wt : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 5 => 2
  | 7 => 3
  | 11 => 4
  | 13 => 4
  | 17 => 1
  | 19 => 2
  | 23 => 3
  | 29 => 4
  | 31 => 5
  | 41 => 6
  | _ => 0

def clock : List Check.Sum := [
  [(2,182),(3,24),(17,10)],
  [(2^2,-1183),(5,22),(3^2,11),(19,7),(3*17,18)],
  [(7,20),(2^3,4732),(3*5,20),(23,4),(3*19,12),(5*17,16),(3^2*17,8)],
  [(13,9),(2^4,-13013),(29,1),(3*23,6),(5*19,10),(7*17,14),(3^2*19,5),(3*5*17,14)],
  [(31,-2),(2^5,26026),(3*11,16),(5*7,16),(5*23,4),(7*19,8),(3^2*23,2),(13*17,6),(3*5*19,8)],
  [(41,-5),(7^2,7),(5*11,14),(2^6,-39039),(3*31,-6),(5*29,-2),(7*23,2),(13*19,3),(3^2*29,-1),(3*5*23,2),(3*11*17,10),(5*7*17,10)],
  [(7*11,12),(3*41,-12),(2^7,44616),(5*31,-8),(7*29,-4),(3^2*31,-4),(3*5*29,-4),(3*11*19,4),(5*7*19,4),(7^2*17,4),(5*11*17,8)],
  [(11^2,5),(5*41,-14),(7*31,-10),(2^8,-39039),(3^2*41,-7),(13*29,-3),(3*5*31,-10),(3*11*23,-2),(5*7*23,-2),(7^2*19,1),(5*11*19,2),(7*11*17,6)],
  [(7*41,-16),(13*31,-6),(2^9,26026),(3*5*41,-16),(3*11*29,-8),(5*7*29,-8),(7^2*23,-2),(5*11*23,-4),(11^2*17,2)],
  [(13*41,-9),(3*11*31,-14),(2^10,-13013),(5*7*31,-14),(7^2*29,-5),(5*11*29,-10),(7*11*23,-6),(11^2*19,-1)],
  [(3*11*41,-20),(5*7*41,-20),(7^2*31,-8),(5*11*31,-16),(2^11,4732),(7*11*29,-12),(11^2*23,-4)],
  [(7^2*41,-11),(5*11*41,-22),(7*11*31,-18),(11^2*29,-7),(2^12,-1183)],
  [(7*11*41,-24),(11^2*31,-10),(2^13,182)],
  [(11^2*41,-13),(2^14,-13)]]

theorem homogeneous : graded slots wt 14 clock = true := by decide +kernel

variable {K : Type*} [Field K] {σ : ℕ → K} {a b c d e h i j k l u : K}

def assign (a b c d e h i j k l u : K) : ℕ → K
  | 2 => 1
  | 3 => a
  | 5 => b
  | 7 => c
  | 11 => d
  | 13 => e
  | 17 => h
  | 19 => i
  | 23 => j
  | 29 => k
  | 31 => l
  | 41 => u
  | _ => 0

set_option maxHeartbeats 1400000 in
theorem pack
    (v : Rows 1 (2*a) (a^2+2*b) (2*(a*b+c)) e (2*(a*d+b*c)) (c^2+2*b*d) (2*c*d)
      (d^2) h i j k l (-u)) : Zeroes (assign a b c d e h i j k l u) clock := by
  unfold clock
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  apply Zeroes.cons
  exact empty _
  all_goals
    simp only [Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31),
      value_prime _ (by decide : Nat.Prime 41),assign,
      Int.cast_neg,Int.cast_ofNat,add_zero]
  · linear_combination 13*v.last
  · linear_combination v.eq13
  · linear_combination v.eq12
  · linear_combination v.eq11
  · linear_combination v.eq10
  · linear_combination v.eq9
  · linear_combination v.eq8
  · linear_combination v.eq7
  · linear_combination v.eq6
  · linear_combination v.eq5
  · linear_combination v.eq4
  · linear_combination v.eq3
  · linear_combination v.eq2
  · linear_combination v.eq1

end J2.EightLight.Quartic
