module

public import J2.ThreeNinetyOne.Eleven.ShortForm

/-! # The common inner scale cannot have zero cubic parameter -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

open Septic.Test
namespace Solve

def seed (i : ℕ) : Term := if i = 0 then ((1:ℕ):Term) else ((0:ℕ):Term)

theorem seed_ok (σ : ℕ → K) : Match (holds σ) n seed (1:K[X]).coeff := by
  intro i _
  rw [coeff_one,seed]
  split
  · simpa using (rules σ).num 1
  simpa using (rules σ).num 0

theorem first_check : Check.modZero 7
    (Check.minus (low2 seed ((1:ℕ):Term) (var 3) (var 5) 2).terms [(5,3),(9,3)]) = true := by
  decide +kernel

theorem mean_check : Check.modZero 7
    (Check.minus (meanSlot seed ((1:ℕ):Term) (var 3)
      (((0:ℕ):Term) - var 3*var 3)).terms [(243,3)]) = true := by decide +kernel

theorem zero_low [CharP K 7] (h : low2 (1:K[X]).coeff 1 v z 2 = 0) : z = -(v*v) := by
  let σ := args (1:K) v z
  have T := rules σ
  have he := (T.second (n:=6) (by decide) (seed_ok σ) (T.num 1) (var_ok σ Nat.prime_three)
    (var_ok σ (by decide : Nat.Prime 5)) 2 (by decide)).eq first_check
  simp only [Check.eval,show (9:ℕ)=3*3 by decide,Check.value_mul,
    Check.value_prime σ (by decide : Nat.Prime 5),Check.value_prime σ Nat.prime_three,
    σ,args,Nat.cast_one,Int.cast_ofNat,add_zero] at he
  norm_num at he
  rw [h,← mul_add] at he
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he.symm).resolve_left (char_ne 3 (by decide)))

theorem zero_mean [CharP K 7] (h : meanSlot (1:K[X]).coeff 1 v (-(v*v)) = 0) : v = 0 := by
  let σ := fun _ : ℕ => v
  have T := rules σ
  have hv := var_ok σ Nat.prime_three
  have he := (T.mean (seed_ok σ) (T.num 1) hv (T.sub (T.num 0) (T.mul hv hv))).eq mean_check
  simp only [Check.eval,show (243:ℕ)=3*3*3*3*3 by decide,Check.value_mul,
    Check.value_prime σ Nat.prime_three,σ,Nat.cast_one,Nat.cast_zero,zero_sub,h,
    Int.cast_ofNat,add_zero] at he
  by_contra hn
  exact (mul_ne_zero (char_ne (K:=K) 3 (by decide))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn hn) hn) hn) hn)) he.symm

end Solve

theorem Full.nonconstant [CharP K 7] (s : Full f g r w v z a) (ha : a = 0) (hu : w = 1) :
    False := by
  subst w
  have hz := Solve.zero_low (s.low 0 (by decide))
  have he := s.mean (by norm_num [low2,peel,force2,move,back,coeff_one])
  rw [hz] at he
  have hv := Solve.zero_mean he
  exact s.active ha hv (by simp [hz,hv])

theorem Form.last (s : Form f g r w v z a) : low2 w.coeff 1 v z 5 = 0 := by
  have hh (i : ℕ) (hi : 3 ≤ i) (hj : i ≤ 5) : w.coeff i = 0 := by
    rw [s.root.coeff (by omega : i < 7)]
    exact coeff_eq_zero_of_natDegree_lt (by
      have ht : (L v).natDegree ≤ 1 := natDegree_add_le_of_degree_le
        (by simp) ((natDegree_C_mul_le ..).trans natDegree_X.le)
      rw [natDegree_pow]; omega)
  norm_num [low2,peel,force2,move,back,hh 3 (by decide) (by decide),
    hh 4 (by decide) (by decide),hh 5 (by decide) (by decide)]

end Short

end J2.ThreeNinetyOne.Eleven
