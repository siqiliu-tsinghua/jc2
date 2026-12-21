module

public import J2.ThreeNinetyOne.Eleven.ThirteenScale

/-! # Cancellation of the constant factor in the mean equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Center

/-- Remove the fourth power of the constant coefficient before reduction. -/
def core (t : ℕ → K) (d z : K) :=
  d^4*(t 0^4*t 5 + 8*t 0^3*(t 1*t 4 + t 2*t 3) +
    28*t 0^2*(t 1^2*t 3+t 1*t 2^2) + 56*t 0*t 1^3*t 2 + 14*t 1^5) -
  d^2*z*(4*t 0^2*t 3 + 24*t 0*t 1*t 2 + 20*t 1^3) + 6*t 1*z^2

set_option maxHeartbeats 1500000 in
theorem expand (t : ℕ → K) (z : K) :
    let g (i : ℕ) := conv t t i - (if i = 2 then z else ((0:ℕ):K))
    conv (conv t (conv (conv g g) g)) (fun i => g i-der g i) 5 = -t 0^4*core t 1 z := by
  norm_num [conv,der,acc,core]
  ring

theorem factor (s : ℕ → K) (u v p : K) (k i : ℕ) :
    meanAux s (p*u) (p*v) k i = p*meanAux s u v k i := by
  induction k generalizing i with
  | zero => simp [meanAux]
  | succ k ih =>
    have he := Single.move_factor (x:=s) (y:=s) (c:=1) (fun j => (one_mul _).symm)
      i 1 u v p
    simp only [meanAux,he,acc_sum,Nat.cast_zero,mul_one,atIndex_eq,ih]
    rw [mul_sub,mul_sub,mul_zero,Finset.mul_sum]
    simp only [mul_left_comm p]

theorem shift (s : ℕ → K) (q z : K) (hd : d ≠ 0) (hp : p ≠ 0) :
    core (meanAux s p q 6) d z =
      d^4*p^5*core (meanAux s 1 (d*q/(d*p)) 6) 1 (z/(d*p)^2) := by
  have he (i : ℕ) := factor s 1 (d*q/(d*p)) p 6 i
  simp only [mul_one,mul_div_mul_left _ _ hd,mul_div_cancel₀ _ hp] at he
  rw [mul_div_mul_left _ _ hd]
  simp only [core,he]
  field_simp

theorem zero [CharZero K] (y : Window O h p q d z a b A B D Z) :
    core (meanAux h.coeff p q 6) d z = 0 := by
  obtain ⟨f,g,c,e,w⟩ := y.origin
  have hm := w.sys.mean
  unfold meanSlot at hm
  rw [expand] at hm
  have ht : meanAux h.coeff 1 (d*q/(d*p)) 6 0 = 43 := by
    norm_num [meanAux,move,back,acc,y.one]
  rw [ht] at hm
  rw [shift _ _ _ (left_ne_zero_of_mul y.nz) (right_ne_zero_of_mul y.nz),
    (mul_eq_zero.mp hm).resolve_left (by norm_num),mul_zero]

end Center

end Thirteen

end J2.ThreeNinetyOne.Eleven
