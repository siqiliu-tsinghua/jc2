module

public import J2.ThreeNinetyOne.Eleven.ShortResult

/-! # Read off the coefficients of the two residual factors -/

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

structure Output (g r : K[X]) (v z a p : K) : Prop where
  g₁ : g.coeff 1 = 3*p
  g₂ : g.coeff 2 = 3*p^2
  g₃ : g.coeff 3 = p^3
  g₄ : g.coeff 4 = 0
  g₅ : g.coeff 5 = 0
  g₆ : g.coeff 6 = 0
  r₁ : r.coeff 1 = -3*p
  r₂ : r.coeff 2 = -p^2
  r₃ : p*r.coeff 3 = 3*p^4
  param : a = r.coeff 3+3*p^3
  vel : p*v = p^2
  gap : z = p^2-v^2

theorem solved [CharP K 7] (s : Core g r w v z a) (ha : a ≠ 0) :
    ∃ p, Output g r v z a p := by
  let p := 5*g.coeff 1
  have hy := finish s ha
  have e0 := hy [(37,1)] (by decide)
  have e1 := hy [(31,1)] (by decide)
  have e2 := hy [(29,1)] (by decide)
  have e3 := hy [(8,-1),(23,1)] (by decide)
  have e4 := hy [(7,-1),(8,-3),(13,1)] (by decide)
  have e5 := hy [(4,-1),(9,1),(11,1)] (by decide)
  have e6 := hy [(4,1),(19,1)] (by decide)
  have e7 := hy [(2,3),(17,1)] (by decide)
  have e8 := hy [(14,1),(16,-3)] (by decide)
  have e9 := hy [(4,-3),(5,1)] (by decide)
  have e10 := hy [(4,-1),(6,1)] (by decide)
  simp only [Check.eval,show (4:ℕ)=2*2 by decide,show (6:ℕ)=2*3 by decide,
    show (8:ℕ)=2*2*2 by decide,show (9:ℕ)=3*3 by decide,show (14:ℕ)=2*7 by decide,
    show (16:ℕ)=2*2*2*2 by decide,Check.value_mul,
    Check.value_prime _ (by decide : Nat.Prime 2),
    Check.value_prime _ (by decide : Nat.Prime 3),
    Check.value_prime _ (by decide : Nat.Prime 5),
    Check.value_prime _ (by decide : Nat.Prime 7),
    Check.value_prime _ (by decide : Nat.Prime 11),
    Check.value_prime _ (by decide : Nat.Prime 13),
    Check.value_prime _ (by decide : Nat.Prime 17),
    Check.value_prime _ (by decide : Nat.Prime 19),
    Check.value_prime _ (by decide : Nat.Prime 23),
    Check.value_prime _ (by decide : Nat.Prime 29),
    Check.value_prime _ (by decide : Nat.Prime 31),
    Check.value_prime _ (by decide : Nat.Prime 37),
    point,Int.cast_one,Int.cast_neg,Int.cast_ofNat,one_mul,add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  refine ⟨p,?_,?_,?_,e2,e1,e0,?_,?_,?_,?_,?_,?_⟩ <;> unfold p
  · linear_combination -2*g.coeff 1*h₇
  · linear_combination e9
  · linear_combination e3
  · linear_combination e7
  · linear_combination e6
  · linear_combination e8
  · linear_combination e4
  · linear_combination e10
  linear_combination e5

end Solve

end Short

end J2.ThreeNinetyOne.Eleven
