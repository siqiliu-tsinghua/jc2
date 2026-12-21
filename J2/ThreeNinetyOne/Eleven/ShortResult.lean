module

public import J2.ThreeNinetyOne.Eleven.ShortCertificate
public import J2.ThreeNinetyOne.Eleven.ShortEvaluation

/-! # The nonzero cubic parameter forces a zero fourth coefficient -/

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

variable [CharP K 7] (s : Core g r w v z a)
include s

theorem fourth_zero (ha : a ≠ 0) : g.coeff 4 = 0 := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have hx : (7:K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg C h₇
  have ht : 5*GD.radial (r*g) = C a*X^3*g := by
    have he := s.eqn
    simp only [GD.radial,derivative_mul] at *
    linear_combination he + r*X*derivative g*hx
  have hh := congrArg (fun f => f.coeff 7) ht
  simp only [coeff_ofNat_mul,radial_coeff,Nat.cast_ofNat,h₇,zero_mul,mul_zero,
    mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide : 3 ≤ 7)] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left ha

def results : List Check.Sum :=
  [[(37,1)],[(31,1)],[(29,1)],[(8,-1),(23,1)],
   [(7,-1),(8,-3),(13,1)],[(4,-1),(9,1),(11,1)],[(4,1),(19,1)],[(2,3),(17,1)],
   [(14,1),(16,-3)],[(4,-3),(5,1)],[(4,-1),(6,1)]]

theorem finish (ha : a ≠ 0) : Check.Zeroes (point g r v z a) results := by
  have hi := system_ok s rows_checked
  have hu : Check.Zeroes (point g r v z a) input := by
    have hx : input = input.take 12 ++ [[(29,1)]] := by decide +kernel
    rw [hx]
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hi t ht
    rw [List.mem_singleton] at ht
    subst t
    simp [Check.eval,Check.value_prime _ (by decide : Nat.Prime 29),point,fourth_zero s ha]
  have hy := sound hu verified
  have he : results = ((trace.map Line.target).reverse ++ input).take 11 := by decide +kernel
  rw [he]
  exact fun p hp => hy p (List.mem_of_mem_take hp)

end Solve

end Short

end J2.ThreeNinetyOne.Eleven
