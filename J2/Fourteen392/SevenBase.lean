module

public import J2.Fourteen392.FormKnown
public import J2.Check.Modular

/-! # 七点消元所用的关系

以素数 2、3、5、7 编码 b、c、d、e，11 编码单根 y。乘子为 e 的行用 G 的常数项非零约去。
-/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Seven
open Check

variable {K : Type*} [Field K] [CharP K 29] {σ : ℕ → K} {ps : List Check.Sum} {g : Check.Sum}
    {b c d e f1 f2 f3 f4 f5 f6 f7 : K} {r : Combo}

def point (b c d e y : K) (m : ℕ) := if m = 2 then b else if m = 3 then c else
  if m = 5 then d else if m = 7 then e else y

theorem step (h : Zeroes σ ps) (hc : modProof 29 ps (0,0,g) r = true) :
    Zeroes σ (g::ps) := h.cons (h.modProof hc)

theorem stepE (he : value σ 7 ≠ 0) (h : Zeroes σ ps)
    (hc : modProof 29 ps (0,0,times (7,1) g) r = true) :
    Zeroes σ (g::ps) := by
  have hh : Check.eval σ (times (7,1) g) = 0 := h.modProof hc
  rw [eval_times,Int.cast_one,one_mul] at hh
  exact h.cons ((mul_eq_zero.mp hh).resolve_left he)

def flat8 : Check.Sum := [(2^4,2),(2^1*3^2,27),(2^2*5^1,27),(3^1*7^1,3),(5^2,16)]
def flat9 : Check.Sum := [(2^3*3^1,8),(3^3,9),(2^2*7^1,27),(2^1*3^1*5^1,25),(5^1*7^1,3)]
def flat10 : Check.Sum := [(2^2*3^2,1),(2^3*5^1,26),(2^1*3^1*7^1,27),(3^2*5^1,27),(7^2,16),(2^1*5^2,28)]
def flat11 : Check.Sum := [(2^3*7^1,11),(2^2*3^1*5^1,21),(3^2*7^1,26),(2^1*5^1*7^1,6),(3^1*5^2,12)]
def flat : List Check.Sum := [flat11,flat10,flat9,flat8]

omit [CharP K 29] in
set_option maxHeartbeats 1400000 in
theorem flat_data (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 0 b c d e) :
    Zeroes (point b c d e 0) flat := by
  have h0 : Zeroes (point b c d e 0) [] := by simp [Zeroes]
  have h8 : Check.eval (point b c d e 0) flat8 = 0 := by
    simp only [flat8,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val8
  have h9 : Check.eval (point b c d e 0) flat9 = 0 := by
    simp only [flat9,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val9
  have h10 : Check.eval (point b c d e 0) flat10 = 0 := by
    simp only [flat10,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val10
  have h11 : Check.eval (point b c d e 0) flat11 = 0 := by
    simp only [flat11,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val11
  exact ((((h0.cons h8).cons h9).cons h10).cons h11)

def base8 : Check.Sum := [(1,23),(2^1,21),(3^1,9),(2^2,8),(5^1,3),(2^1*3^1,12),(7^1,8),(2^3,6),(3^2,12),(2^1*5^1,24),(2^2*3^1,24),(2^1*7^1,25),(3^1*5^1,25),(2^4,2),(2^1*3^2,27),(2^2*5^1,27),(3^1*7^1,3),(5^2,16)]
def base9 : Check.Sum := [(2^1,11),(3^1,9),(2^2,4),(5^1,5),(7^1,2),(2^3,22),(3^2,19),(2^1*5^1,9),(2^2*3^1,15),(2^1*7^1,10),(3^1*5^1,10),(2^4,10),(2^1*3^2,17),(2^2*5^1,17),(3^1*7^1,21),(2^3*3^1,8),(5^2,25),(3^3,9),(2^2*7^1,27),(2^1*3^1*5^1,25),(5^1*7^1,3)]
def base10 : Check.Sum := [(3^1,13),(5^1,14),(2^1*3^1,10),(7^1,26),(3^2,13),(2^1*5^1,28),(2^2*3^1,26),(2^1*7^1,18),(3^1*5^1,3),(2^1*3^2,17),(2^2*5^1,25),(3^1*7^1,11),(2^3*3^1,25),(5^2,20),(3^3,1),(2^2*7^1,10),(2^1*3^1*5^1,13),(5^1*7^1,13),(2^2*3^2,1),(2^3*5^1,26),(2^1*3^1*7^1,27),(3^2*5^1,27),(7^2,16),(2^1*5^2,28)]
def base11 : Check.Sum := [(5^1,12),(7^1,26),(2^1*5^1,7),(2^1*7^1,23),(3^1*5^1,12),(2^2*5^1,24),(3^1*7^1,13),(5^2,3),(2^2*7^1,5),(2^1*3^1*5^1,9),(5^1*7^1,25),(2^3*5^1,3),(2^1*3^1*7^1,8),(3^2*5^1,21),(7^2,23),(2^1*5^2,13),(2^3*7^1,11),(2^2*3^1*5^1,21),(3^2*7^1,26),(2^1*5^1*7^1,6),(3^1*5^2,12)]
def base : List Check.Sum := [base11,base10,base9,base8]

omit [CharP K 29] in
set_option maxHeartbeats 1400000 in
theorem base_data (y : K) (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 1 b c d e) :
    Zeroes (point b c d e y) base := by
  have h0 : Zeroes (point b c d e y) [] := by simp [Zeroes]
  have h8 : Check.eval (point b c d e y) base8 = 0 := by
    simp only [base8,Check.eval,value_one,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val8
  have h9 : Check.eval (point b c d e y) base9 = 0 := by
    simp only [base9,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val9
  have h10 : Check.eval (point b c d e y) base10 = 0 := by
    simp only [base10,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val10
  have h11 : Check.eval (point b c d e y) base11 = 0 := by
    simp only [base11,Check.eval,value_mul,value_pow,
      value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7)]
    norm_num [point]
    linear_combination h.val11
  exact ((((h0.cons h8).cons h9).cons h10).cons h11)

def flatRows : Combo := [(3,560,2),(3,630,19),(3,700,7),(3,875,12),(3,588,10),(3,735,28),(3,686,14),(2,450,20),(2,500,21),(2,625,23),(2,336,24),(2,378,15),(2,525,17),(2,392,7),(2,441,4),(2,490,23),(1,270,12),(1,375,16),(1,224,11),(1,252,10),(1,280,9),(1,350,14),(1,294,18),(1,343,20),(0,162,16),(0,180,1),(0,200,21),(0,225,12),(0,250,9),(0,168,10),(0,189,12),(0,210,10),(0,196,17),(0,245,9)]

set_option maxHeartbeats 1200000 in
theorem flat_eq : modProof 29 flat (0,0,[(7^5,1)]) flatRows = true := by decide +kernel

theorem nonflat (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 0 b c d e) (he : e ≠ 0) : False := by
  have ht : Check.eval (point b c d e 0) [(7^5,1)] = 0 := (flat_data h).modProof flat_eq
  rw [Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 7)] at ht
  exact (pow_ne_zero 5 he) (by simpa [point,Check.eval] using ht)


end J2.Fourteen392.Seven
