module

public import J2.ThreeNinetyOne.Eleven.SepticLow

/-! # The two nonzero leading terms and the possible nonzero velocities -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Test

section
variable [CharP K 7]

theorem second (tall : Bool) (u v z : K) (hi : i < 10) :
    low2 (model K tall) u v z (2+i) = (weightAt tall i:K)*(3*(v^2+z)) := by
  let σ := args u v z
  have hr : holds σ (Test.row tall i) (low2 (model K tall) u v z (2+i)) := by
    rw [Test.row,ite_eq_left hi]
    exact (rules σ).second (by decide) (base_ok σ tall)
      (var_ok σ Nat.prime_two) (var_ok σ Nat.prime_three) (var_ok σ (by decide : Nat.Prime 5))
      (2+i) (by omega)
  rw [hr.eq (List.all_eq_true.mp (low_ok tall) i (List.mem_range.mpr (by omega))),
    expected,ite_eq_left hi,Check.eval_times,Check.value_one]
  simp only [Check.eval,show (9:ℕ) = 3*3 by decide,Check.value_mul,
    Check.value_prime σ Nat.prime_three,Check.value_prime σ (by decide : Nat.Prime 5)]
  norm_num [σ,args]
  ring_nf
  simp

theorem third (tall : Bool) (u v z : K) (hi : i < 9) :
    low3 (model K tall) u v z (3+i) = (weightAt tall i:K)*(4*v*(3*v^2-z)) := by
  let σ := args u v z
  have hn : ¬ i+10 < 10 := by omega
  have hr : holds σ (Test.row tall (i+10)) (low3 (model K tall) u v z (3+i)) := by
    rw [Test.row,ite_eq_right hn,Nat.add_sub_cancel]
    exact (rules σ).third (by decide) (base_ok σ tall)
      (var_ok σ Nat.prime_two) (var_ok σ Nat.prime_three) (var_ok σ (by decide : Nat.Prime 5))
      (3+i) (by omega)
  rw [hr.eq (List.all_eq_true.mp (low_ok tall) (i+10) (List.mem_range.mpr (by omega))),
    expected,ite_eq_right hn,Nat.add_sub_cancel,Check.eval_times,Check.value_one]
  simp only [Check.eval,show (15:ℕ) = 3*5 by decide,show (27:ℕ) = 3*3*3 by decide,
    Check.value_mul,Check.value_prime σ Nat.prime_three,Check.value_prime σ (by decide : Nat.Prime 5)]
  norm_num [σ,args]
  ring_nf
  simp

theorem mean (tall : Bool) (u v z : K) :
    meanSlot (Single.stretch (model K tall) u) ((1:ℕ):K) v z = 2*v*z*(z-4*v^2) := by
  let σ := args u v z
  have hr : holds σ (Test.mean tall)
      (meanSlot (Single.stretch (model K tall) u) ((1:ℕ):K) v z) := by
    have T := rules σ
    refine T.mean ?_ (T.num 1) (var_ok σ Nat.prime_three) (var_ok σ (by decide : Nat.Prime 5))
    intro j hj
    refine T.mul (base_ok σ tall j hj) ?_
    clear hj
    induction j with
    | zero => exact T.num 1
    | succ j ih => exact T.mul ih (var_ok σ Nat.prime_two)
  rw [hr.eq (mean_ok tall)]
  simp only [Check.eval,show (75:ℕ) = 3*5*5 by decide,show (135:ℕ) = 3*3*3*5 by decide,
    Check.value_mul,Check.value_prime σ Nat.prime_three,Check.value_prime σ (by decide : Nat.Prime 5)]
  norm_num [σ,args]
  ring

end

variable [CharP (ResidueField O) 7] {tall : Bool}

theorem directions (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) tall)) (hv : V ≠ 0) :
    Z = 0 ∨ Z = 4*V^2 := by
  have hr := Single.preserve (residue_rules O) hh x.ru x.rv x.rz 47 (by decide)
  simp only [Single.equations,show ¬ 47 < 26 by decide,show ¬ 47 < 47 by decide,ite_false,
    ite_true,Single.scaled_mean x,mean] at hr
  have hn : (2:ResidueField O) ≠ 0 := char_ne 2 (by decide)
  simpa only [mul_eq_zero,hn,hv,false_or,sub_eq_zero] using hr.of_eq_zero rfl

end Septic

end J2.ThreeNinetyOne.Eleven
