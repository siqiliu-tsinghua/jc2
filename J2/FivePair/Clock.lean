module

public import J2.FivePair.Mother
public import J2.FivePair.Eliminate

/-! # Eight coefficient rows of the normalized clock -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A H L f g S : K[X]} {a b c r t v w : K}

open Check

private def assign (r b : K) (g : K[X]) (n : ℕ) : K :=
  if n = 2 then r else if n = 3 then b else
  if n = 5 then g.coeff 0 else
  if n = 7 then g.coeff 1 else
  if n = 11 then g.coeff 2 else
  if n = 13 then g.coeff 3 else
  if n = 17 then g.coeff 4 else
  g.coeff 5

local macro "decode_clock " s:ident : tactic =>
  `(tactic| simp only [value_one,
    show value $s 10 = value $s 2*value $s 5 from value_mul $s 2 5,
    show value $s 15 = value $s 3*value $s 5 from value_mul $s 3 5,
    show value $s 14 = value $s 2*value $s 7 from value_mul $s 2 7,
    show value $s 21 = value $s 3*value $s 7 from value_mul $s 3 7,
    show value $s 22 = value $s 2*value $s 11 from value_mul $s 2 11,
    show value $s 33 = value $s 3*value $s 11 from value_mul $s 3 11,
    show value $s 26 = value $s 2*value $s 13 from value_mul $s 2 13,
    show value $s 39 = value $s 3*value $s 13 from value_mul $s 3 13,
    show value $s 34 = value $s 2*value $s 17 from value_mul $s 2 17,
    show value $s 51 = value $s 3*value $s 17 from value_mul $s 3 17,
    show value $s 38 = value $s 2*value $s 19 from value_mul $s 2 19,
    show value $s 57 = value $s 3*value $s 19 from value_mul $s 3 19,
    value_prime $s (by decide : Nat.Prime 2),
    value_prime $s (by decide : Nat.Prime 3),
    value_prime $s (by decide : Nat.Prime 5),
    value_prime $s (by decide : Nat.Prime 7),
    value_prime $s (by decide : Nat.Prime 11),
    value_prime $s (by decide : Nat.Prime 13),
    value_prime $s (by decide : Nat.Prime 17),
    value_prime $s (by decide : Nat.Prime 19)])

theorem Relation.expanded (h : Relation (X*(X-1)) (quadratic r b) g (-4)) :
    C 11*g+C (10*(r-1-b)-22)*(X*g)+C (9*b-21*(r-1-b))*(X^2*g)+C (-20*b)*(X^3*g)
    + C (-4)*(X*derivative g)+C (4*(1-(r-1-b)))*(X^2*derivative g)
    + C (4*(r-1-b-b))*(X^3*derivative g)+C (4*b)*(X^4*derivative g) = C 4 := by
  unfold Relation quadratic at h
  norm_num [map_ofNat,derivative_mul,derivative_pow] at h ⊢
  linear_combination -h

set_option maxHeartbeats 2200000 in
private theorem Relation.clock_rows (h : Relation (X*(X-1)) (quadratic r b) g (-4))
    (hd : g.natDegree ≤ 5) : Zeroes (assign r b g) Exact.clock := by
  let σ := assign r b g
  have hg (i : ℕ) (hi : 5 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have he (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) h.expanded
  simp only [coeff_add,coeff_C_mul] at he
  change Zeroes σ _
  rw [Exact.clock]
  refine (((((((((Check.empty σ).cons ?seven).cons ?six).cons ?five).cons ?four).cons ?three).cons ?two).cons ?one).cons ?zero)
  all_goals
    simp only [Check.eval]
    decode_clock σ
    norm_num [σ,assign]
  case' zero => have ht := he 0
  case' one => have ht := he 1
  case' two => have ht := he 2
  case' three => have ht := he 3
  case' four => have ht := he 4
  case' five => have ht := he 5
  case' six => have ht := he 6
  case' seven => have ht := he 7
  all_goals
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_derivative,hg] at ht
    linear_combination ht

theorem Relation.eliminate [CharZero K] (h : Relation (X*(X-1)) (quadratic r b) g (-4))
    (hd : g.natDegree ≤ 5) :
    (r = 1 ∨ Horner.val (r^7) Exact.seventh = 0) ∧
    (r = 1 → 5*b^3+6*b^2+20*b+120 = 0) := by
  have hu := Exact.eliminate (h.clock_rows hd)
  rw [value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3)] at hu
  exact hu

end J2.FivePair
