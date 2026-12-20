module

public import J2.CubicPrime.Binary
public import J2.Check.Saturate

/-! # The three linear factors at the prime 37 -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

open Check Fifteen37
local notation "L" => Good.linear

def xyz (a b c : K) (i : ℕ) := if i = 2 then a else if i = 3 then b else c

def triple (m n k : ℕ) := (Fifteen37.row m n).prod (bin 5 k)

theorem triple_read (a b c : K) (m n k : ℕ) :
    ModelsCoeffs (xyz a b c) (triple m n k) (L a^m*L b^n*L c^k) :=
  ((bin_read _ _ (by decide : Nat.Prime 2)).prod
    (bin_read _ _ (by decide : Nat.Prime 3))).prod (bin_read _ _ (by decide : Nat.Prime 5))

def high : Check.Sum := [(36,28),(60,8),(90,3),(100,5),(150,2),(225,29)]
def low (i : ℕ) := triple 28 13 1 i
def center := minus (triple 26 20 30 37) [(5^37,1)]
def tripleRows (i : ℕ) := [high,low i,center]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem high_cancel : modCancel 37 (2^24*3^18*5^28) [triple 26 20 30 74] high
    [[[(0,1,1)]]] = true := by decide +kernel

theorem triple_rows [CharP K 37] (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ht : (L a^26*L b^20*L c^30).coeff 37 = c^37)
    (hh : (L a^26*L b^20*L c^30).coeff 74 = 0)
    (hz : (L a^28*L b^13*L c).coeff i = 0) :
    Zeroes (xyz a b c) (tripleRows i) := by
  have h0 : Zeroes (xyz a b c) [triple 26 20 30 74] := by
    intro q hq
    rw [List.mem_singleton] at hq
    rw [hq,triple_read,hh]
  have h1 := h0.cancel (by
    rw [value_mul,value_mul,value_pow,value_pow,value_pow,
      value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5)]
    simp [xyz,ha,hb,hc]) high_cancel
  intro q hq
  simp only [tripleRows,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact h1 _ List.mem_cons_self
  · rw [low,triple_read,pow_one,hz]
  rw [center,eval_minus,triple_read,ht,Check.eval,value_pow,
    value_prime _ (by decide : Nat.Prime 5)]
  simp [xyz,Check.eval]

end J2.CubicPrime
