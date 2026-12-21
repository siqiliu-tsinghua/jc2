module

public import J2.ThreeNinetyOne.Eleven.SeventhCongruence
public import J2.ThreeNinetyOne.Eleven.CubicProducts

/-! # Integer expansions for the first six rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def frontArray (i j : ℕ) : Array2 := fun a =>
  let v := coeffs i j
  v.1*powers 59 (i+2) a+v.2.1*powers 59 (i+1) a+v.2.2*powers 59 i a

def farArray (i j : ℕ) : Array2 := fun a =>
  derivSlot (39+(i-j)) a-5*j*powers 70 (39+(i-j)) a

def tailArray (i : ℕ) : Array2 := fun a =>
  ∑ j ∈ Finset.range (i+1), convolution (powers 59 j) (farArray i j) a

theorem eval_front (p q : K) (hi : i < 6) (j : ℕ) :
    eval2 p q 7 (frontArray i j) = front (cubic p q^59) i j := by
  unfold front
  rw [← eval_powers p q (by omega : i+2 ≤ 7) (by omega),
      ← eval_powers p q (by omega : i+1 ≤ 7) (by omega),
      ← eval_powers p q (by omega : i ≤ 7) (by omega)]
  simp only [eval2,frontArray,Int.cast_add,Int.cast_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eval_far [CharZero K] (p q : K) (hi : i < 6) (j : ℕ) :
    eval2 p q 44 (farArray i j) =
      (cubic p q^69*GD.radial (cubic p q)).coeff (39+(i-j)) -
      5*j*(cubic p q^70).coeff (39+(i-j)) := by
  rw [← eval_deriv p q (by omega) (by omega),
      ← eval_powers p q (by omega : 39+(i-j) ≤ 44) (by omega)]
  simp only [eval2,farArray,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eval_tail [CharZero K] (p q : K) (hi : i < 6) :
    eval2 p q 49 (tailArray i) =
      ∑ j ∈ Finset.range (i+1), (cubic p q^59).coeff j *
        ((cubic p q^69*GD.radial (cubic p q)).coeff (39+(i-j)) -
        5*j*(cubic p q^70).coeff (39+(i-j))) := by
  simp only [eval2,tailArray,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [← eval_powers p q (by omega : j ≤ 5) (by omega),← eval_far p q hi j]
  exact eval_convolution p q _ _

end DoublePlus

end J2.ThreeNinetyOne.Eleven
