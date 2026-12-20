module

public import J2.Fourteen392.SevenSpan
public import J2.Check.PackedFrobenius

/-! # 二十四次方程的四个因子与根坐标方程 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Seven
open Check Check.Packed

variable {K : Type*} [Field K] [CharP K 29] {σ : ℕ → K}

def fac1 : Codes := [(1,13),(2,1)]
def fac6 : Codes := [(1,27),(2,5),(4,28),(8,15),(16,20),(64,1)]
def fac7 : Codes := [(1,16),(2,16),(4,12),(8,8),(16,22),(32,13),(64,3),(128,1)]
def fac10 : Codes := [(1,19),(2,4),(4,15),(8,12),(16,26),(32,21),(64,9),(128,13),(256,4),(512,28),(1024,1)]

def splitProduct := Check.mul (unpack 11 fac1) (Check.mul (unpack 11 fac6)
  (Check.mul (unpack 11 fac7) (unpack 11 fac10)))

theorem splitCheck : modProof 29 list37 (0,0,splitProduct) [(0,1,1)] = true := by decide +kernel

theorem split (h : Zeroes σ list37) :
    eval σ (unpack 11 fac1) = 0 ∨ eval σ (unpack 11 fac6) = 0 ∨
    eval σ (unpack 11 fac7) = 0 ∨ eval σ (unpack 11 fac10) = 0 := by
  have hh : eval σ splitProduct = 0 := h.modProof splitCheck
  simpa only [splitProduct,eval_mul,mul_eq_zero] using hh

def rootEq : Check.Sum := [(1,3),(2^1,9),(3^1,3),(2^2,6),(5^1,8),(2^1*3^1,24),(7^1,27),(2^3,8),(3^2,27),(2^1*5^1,25),(11^1,16),(2^2*3^1,27),(2^1*7^1,3),(3^1*5^1,3),(2^1*11^1,3),(3^1*11^1,8),(2^2*11^1,12),(5^1*11^1,27),(2^1*3^1*11^1,25),(7^1*11^1,3),(2^3*11^1,9),(3^2*11^1,16),(2^1*5^1*11^1,3),(11^2,18),(2^1*11^2,8),(3^1*11^2,27),(2^2*11^2,27),(5^1*11^2,3),(2^1*3^1*11^2,3),(7^1*11^2,20),(11^3,2),(2^1*11^3,27),(3^1*11^3,3),(2^2*11^3,16),(5^1*11^3,20),(11^4,9),(2^1*11^4,3),(3^1*11^4,20),(11^5,16),(2^1*11^5,20),(11^6,20),(11^7,1)]

omit [CharP K 29] in
set_option maxHeartbeats 1400000 in
theorem root_eq {y b c d e f1 f2 f3 f4 f5 f6 f7 : K}
    (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 1 b c d e)
    (hy : y^7+f1*y^6+f2*y^5+f3*y^4+f4*y^3+f5*y^2+f6*y+f7 = 0) :
    eval (point b c d e y) rootEq = 0 := by
  rw [h.val1,h.val2,h.val3,h.val4,h.val5,h.val6,h.val7] at hy
  simp only [rootEq,eval,value_one,value_mul,value_pow,
    value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11)]
  norm_num [point]
  linear_combination hy

def source (q : Codes) := unpack 11 q :: rootEq :: list37


end J2.Fourteen392.Seven
