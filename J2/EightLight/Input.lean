module

public import J2.EightLight.Rows
public import J2.Check.Arithmetic
public import J2.Check.Projective
public import J2.Check.Lanes.Power

/-! # The thirteen interior clock rows as sparse polynomials -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Check

def input (z u : ℕ) : List Check.Sum := [
  [(2,182),(3,10),(17,12)],
  [(2^2,-1183),(5,7),(17*3,9),(19,11)],
  [(2^3,4732),(7,4),(17*5,6),(19*3,8),(23,10)],
  [(2^4,-13013),(11*2^2,1),(17*7,3),(19*5,5),(23*3,7),(29,9)],
  [(2^5,26026),(13*2^4,-2),(19*7,2),(23*5,4),(29*3,6),(31*2^2,8)],
  [(2^6,-39039),(2^6,5*u),(17*13*2^4,-3),(19*11*2^2,-1),(23*7,1),(29*5,3),(31*3*2^2,5),(41*2^4,7)],
  [(2^5,44616),(17*2^4,6*u),(19*13*2^2,-4),(23*11,-2),(31*5,2),(41*3*2^2,4),(43*2^4,6)],
  [(2^6,-39039),(19*2^4,7*u),(23*13*2^2,-5),(29*11,-3),(31*7,-1),(41*5*2^2,1),(43*3*2^4,3),(2^6,5*z)],
  [(2^5,26026),(23*2^2,8*u),(29*13,-6),(31*11,-4),(41*7,-2),(3*2^4,2*z)],
  [(2^4,-13013),(29,9*u),(31*13,-7),(41*11,-5),(43*7,-3),(5*2^2,-1*z)],
  [(2^3,4732),(31,10*u),(41*13,-8),(43*11,-6),(7,-4*z)],
  [(2^2,-1183),(41,11*u),(43*13,-9),(11,-7*z)],
  [(2,182),(43,12*u),(13,-10*z)]]

variable {K : Type*} [Field K] {σ : ℕ → K} {z u : ℕ}

set_option maxHeartbeats 1400000 in
theorem pack (v : Rows (value σ 2) (value σ 17) (value σ 19) (value σ 23) (value σ 29) (value σ 31) (value σ 41) (value σ 43) (z:K) (value σ 3) (value σ 5) (value σ 7) (value σ 11) (value σ 13) (u:K)) :
    Zeroes σ (input z u) := by
  unfold input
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
  exact empty σ
  all_goals
    simp only [Check.eval,value_mul,value_pow,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
      Int.cast_natCast,add_zero]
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

def assignment (p : Fin 13 → K) : ℕ → K
  | 2 => p 0
  | 17 => p 1
  | 19 => p 2
  | 23 => p 3
  | 29 => p 4
  | 31 => p 5
  | 41 => p 6
  | 43 => p 7
  | 3 => p 8
  | 5 => p 9
  | 7 => p 10
  | 11 => p 11
  | 13 => p 12
  | _ => 0

theorem read_back {p : Fin 13 → K} (v : Rows (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (z:K) (p 8) (p 9) (p 10) (p 11) (p 12) (u:K)) :
    Zeroes (assignment p) (input z u) := by
  apply pack
  simp only [value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 17),
    value_prime _ (by decide : Nat.Prime 19),
    value_prime _ (by decide : Nat.Prime 23),
    value_prime _ (by decide : Nat.Prime 29),
    value_prime _ (by decide : Nat.Prime 31),
    value_prime _ (by decide : Nat.Prime 41),
    value_prime _ (by decide : Nat.Prime 43),
    value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),
    value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11),
    value_prime _ (by decide : Nat.Prime 13)]
  exact v

theorem all_zero {p : Fin 13 → K}
    (h0 : value (assignment p) 2 = 0)
    (h1 : value (assignment p) 17 = 0)
    (h2 : value (assignment p) 19 = 0)
    (h3 : value (assignment p) 23 = 0)
    (h4 : value (assignment p) 29 = 0)
    (h5 : value (assignment p) 31 = 0)
    (h6 : value (assignment p) 41 = 0)
    (h7 : value (assignment p) 43 = 0)
    (h8 : value (assignment p) 3 = 0)
    (h9 : value (assignment p) 5 = 0)
    (h10 : value (assignment p) 7 = 0)
    (h11 : value (assignment p) 11 = 0)
    (h12 : value (assignment p) 13 = 0) :
    ∀ k, p k = 0 := by
  simp only [value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 17),
    value_prime _ (by decide : Nat.Prime 19),
    value_prime _ (by decide : Nat.Prime 23),
    value_prime _ (by decide : Nat.Prime 29),
    value_prime _ (by decide : Nat.Prime 31),
    value_prime _ (by decide : Nat.Prime 41),
    value_prime _ (by decide : Nat.Prime 43),
    value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),
    value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11),
    value_prime _ (by decide : Nat.Prime 13)] at *
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

end J2.EightLight
