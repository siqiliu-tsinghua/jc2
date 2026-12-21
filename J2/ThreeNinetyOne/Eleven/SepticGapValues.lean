module

public import J2.ThreeNinetyOne.Eleven.SepticGap

/-! # Reading the two vectors and the mean relation after division -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Gap
open Check.LinearMod

def read (y : ℕ → K) := action 6 (packed values) y

def upper (y : ℕ → K) : ℕ → K
  | 2 => 3*(y 0+y 4)
  | 3 => 2*y 1
  | 4 => 3*y 2
  | 5 => 4*y 3
  | _ => 0

def lower (y : ℕ → K) (u z : K) : ℕ → K
  | 0 => 3*z*(y 0+y 5)+u^2*y 2
  | 1 => 6*z*y 1
  | 2 => 2*z*y 2
  | 3 => 5*z*y 3
  | 5 => 5*u^2*(y 0+y 4)
  | 6 => 6*u^2*y 1
  | 7 => z*(3*y 4+4*y 5)+4*u^2*y 2
  | 8 => 3*z*y 1
  | _ => 0

theorem eval_upper (y : ℕ → K) (hi : i < 9) : read y i = upper y i := by
  interval_cases i <;> norm_num [upper,read,action,Finset.sum_range_succ,packed,values]
  ring

set_option maxHeartbeats 800000 in
theorem eval_lower (y : ℕ → K) (u z : K) (hi : i < 9) :
    z*(read y (18+i)-read y (9+i))+u^2*read y (9+i) = lower y u z i := by
  interval_cases i <;>
    norm_num [lower,read,action,Finset.sum_range_succ,packed,values] <;> ring

theorem eval_mean (y : ℕ → K) :
    read y 27 = 0 ∧ read y 28 = 2*y 2 ∧ read y 29 = y 0+5*y 5 := by
  norm_num [read,action,Finset.sum_range_succ,packed,values]

theorem divided_interp (r : ℕ → K) (u b z : K) (i : ℕ) :
    Single.divided r 1 b z u i =
      z*(low3 r 1 b 1 i-low3 r 1 b 0 i)+u^2*low3 r 1 b 0 i := by
  have hf (j : ℕ) : force3 r 1 b z j =
      z*(force3 r 1 b 1 j-force3 r 1 b 0 j)+force3 r 1 b 0 j := by
    dsimp only [force3]
    ring
  have hp (j : ℕ) (s a c : ℕ → K)
      (he : ∀ l, s l = z*(a l-c l)+c l) (l : ℕ) :
      peel r 6 31 j s l = z*(peel r 6 31 j a l-peel r 6 31 j c l)+peel r 6 31 j c l := by
    simp only [peel,he]
    ring
  have hl := hp 2 _ _ _ (hp 1 _ _ _ (hp 0 _ _ _ hf)) i
  change low3 r 1 b z i = z*(low3 r 1 b 1 i-low3 r 1 b 0 i)+low3 r 1 b 0 i at hl
  rw [Single.divided,hl]
  ring

variable {y : ℕ → ResidueField O}

def Reads (O : ValuationSubring K) (h : K[X]) (b d : K) (y : ℕ → ResidueField O) :=
  ∀ i < 30, Red O (d*Moment.observe h.coeff b i) (read y i)

theorem Reads.upper (hr : Reads O h b d y) (hi : i < 9) :
    Red O (d*high3 h.coeff i) (Gap.upper y i) := by
  rw [← eval_upper y hi]
  simpa only [Moment.observe,hi,↓reduceIte] using hr i (by omega)

theorem Reads.lower (hr : Reads O h b d y) (hu : Red O u U) (hz : Red O z Z) (hi : i < 9) :
    Red O (d*Single.divided h.coeff 1 b z u (3+i)) (Gap.lower y U Z i) := by
  have h₀ := hr (9+i) (by omega)
  have h₁ := hr (18+i) (by omega)
  simp only [Moment.observe,show ¬ 9+i < 9 by omega,show 9+i < 18 by omega,
    show ¬ 18+i < 9 by omega,show ¬ 18+i < 18 by omega,show 18+i < 27 by omega,
    ↓reduceIte,Nat.add_sub_cancel_left,Nat.cast_one,Nat.cast_zero] at h₀ h₁
  rw [divided_interp,← eval_lower y U Z hi]
  convert (hz.mul (h₁.sub h₀)).add ((hu.pow 2).mul h₀) using 1
  ring

theorem Reads.mean (hr : Reads O h (v/u) d y) (hy : Lifted O f g h u v z F G H U V Z) :
    U^2*Z*(2*y 2)-Z^2*(y 0+5*y 5) = 0 := by
  have hm := (((hy.ru.pow 4).mul (hr 27 (by decide))).add
    (((hy.ru.pow 2).mul hy.rz).mul (hr 28 (by decide)))).sub
      ((hy.rz.pow 2).mul (hr 29 (by decide)))
  rw [(eval_mean y).1,(eval_mean y).2.1,(eval_mean y).2.2,mul_zero,zero_add] at hm
  exact hm.of_eq_zero (by linear_combination d*Moment.vanish hy)

end Gap

end Septic

end J2.ThreeNinetyOne.Eleven
