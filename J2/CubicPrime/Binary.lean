module

public import J2.CubicPrime.Shape
public import J2.Fifteen37.Coefficients

/-! # Binary systems obtained from a single free linear factor -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

local notation "L" => Good.linear
open Check Fifteen37

def binary (p m n r s i : ℕ) :=
  [if s = 1 then minus (Fifteen37.row m n p) [(3^p,1)] else Fifteen37.row m n p, Fifteen37.row r s i]

theorem binary_rows {r s : ℕ} (h : (L a^m*L b^n).coeff p = if s = 1 then b^p else 0)
    (h' : (L a^r*L b^s).coeff i = 0) : Zeroes (test a b) (binary p m n r s i) := by
  intro q hq
  simp only [binary,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · split
    · rw [eval_minus,row_read,h,ite_eq_left ‹s = 1›,Check.eval,value_pow,
        value_prime _ (by decide : Nat.Prime 3)]
      simp [test,Check.eval]
    rw [row_read,h,ite_eq_right ‹s ≠ 1›]
  rw [row_read,h']

theorem contract_one [Fact (Nat.Prime p)] [CharP K p]
    (h : contract p A = H.map (frobenius K p)) :
    A.coeff p = (H.coeff 1)^p := by
  have he := congrArg (fun g : K[X] => g.coeff 1) h
  rwa [coeff_contract (Fact.out : Nat.Prime p).ne_zero,one_mul,coeff_map,frobenius_def] at he

theorem vanish_binary [CharP K p] {r s : ℕ} {l : Groups}
    (h : (L a^m*L b^n).coeff p = if s = 1 then b^p else 0)
    (hz : (L a^r*L b^s).coeff i = 0) (he : modPower p (binary p m n r s i) 2 j l = true) :
    a = 0 := by
  have hu := (binary_rows h hz).modPower he
  rw [value_prime _ (by decide : Nat.Prime 2)] at hu
  exact hu

end J2.CubicPrime
