module

public import J2.Eightfold.Five.Rows
public import J2.Check.Arithmetic
public import J2.Check.Projective

/-! # Sparse encoding of the eleven remaining rows -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Check

def input (z u : ℕ) : List Check.Sum := [
  [(2,156),(3,12),(13,10)],
  [(2^2,-858),(5,11),(17,7),(3*13,9)],
  [(2^3,2860),(7*2,10),(19,4),(3*17,6),(5*13,8)],
  [(2^4,-6435),(23*2,1),(3*19,3),(5*17,5),(11*2^3,9),(7*13*2,7)],
  [(2^5,8*z+10296),(5*19,2),(29*2^3,-2),(7*17*2,4),(11*13*2^3,6)],
  [(2^5,-12012),(5*23,-1),(7*19,1),(13*2^4,5*z),(3*29*2^2,-3),(31*2^4,-5),(11*17*2^2,3)],
  [(2^5,8*u+10296),(17*2^3,2*z),(7*23,-2),(5*29*2,-4),(3*31*2^3,-6)],
  [(2^4,-6435),(3*2^3,9*u),(19*2,-1*z),(7*29,-5),(11*23,-3),(5*31*2,-7)],
  [(2^3,2860),(5*2,10*u),(23,-4*z),(7*31,-8),(11*29,-6)],
  [(2^2,-858),(7,11*u),(29,-7*z),(11*31,-9)],
  [(2,156),(11,12*u),(31,-10*z)]]

variable {K : Type*} [Field K] {σ : ℕ → K} {z u : ℕ}

set_option maxHeartbeats 800000 in
theorem pack (v : Rows (value σ 2) (value σ 3) (value σ 5) (value σ 7) (value σ 11) (z:K) (value σ 13) (value σ 17) (value σ 19) (value σ 23) (value σ 29) (value σ 31) (u:K)) :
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
  exact empty σ
  all_goals
    simp only [Check.eval,value_mul,value_pow,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
      Int.cast_natCast,add_zero]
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

def assignment (p : Fin 11 → K) : ℕ → K
  | 2 => p 0
  | 3 => p 1
  | 5 => p 2
  | 7 => p 3
  | 11 => p 4
  | 13 => p 5
  | 17 => p 6
  | 19 => p 7
  | 23 => p 8
  | 29 => p 9
  | 31 => p 10
  | _ => 0

theorem read_back {p : Fin 11 → K} (v : Rows (p 0) (p 1) (p 2) (p 3) (p 4) (z:K) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10)  (u:K)) :
    Zeroes (assignment p) (input z u) := by
  apply pack
  simp only [value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),
    value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11),
    value_prime _ (by decide : Nat.Prime 13),
    value_prime _ (by decide : Nat.Prime 17),
    value_prime _ (by decide : Nat.Prime 19),
    value_prime _ (by decide : Nat.Prime 23),
    value_prime _ (by decide : Nat.Prime 29),
    value_prime _ (by decide : Nat.Prime 31)]
  exact v

theorem all_zero {p : Fin 11 → K}
    (h0 : value (assignment p) 2 = 0)
    (h1 : value (assignment p) 3 = 0)
    (h2 : value (assignment p) 5 = 0)
    (h3 : value (assignment p) 7 = 0)
    (h4 : value (assignment p) 11 = 0)
    (h5 : value (assignment p) 13 = 0)
    (h6 : value (assignment p) 17 = 0)
    (h7 : value (assignment p) 19 = 0)
    (h8 : value (assignment p) 23 = 0)
    (h9 : value (assignment p) 29 = 0)
    (h10 : value (assignment p) 31 = 0) :
    ∀ k, p k = 0 := by
  rw [value_prime _ (by decide : Nat.Prime 2)] at h0
  rw [value_prime _ (by decide : Nat.Prime 3)] at h1
  rw [value_prime _ (by decide : Nat.Prime 5)] at h2
  rw [value_prime _ (by decide : Nat.Prime 7)] at h3
  rw [value_prime _ (by decide : Nat.Prime 11)] at h4
  rw [value_prime _ (by decide : Nat.Prime 13)] at h5
  rw [value_prime _ (by decide : Nat.Prime 17)] at h6
  rw [value_prime _ (by decide : Nat.Prime 19)] at h7
  rw [value_prime _ (by decide : Nat.Prime 23)] at h8
  rw [value_prime _ (by decide : Nat.Prime 29)] at h9
  rw [value_prime _ (by decide : Nat.Prime 31)] at h10
  intro k
  fin_cases k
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

end J2.Eightfold.Mother.Five
