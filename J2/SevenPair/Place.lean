module

public import J2.SevenPair.Clock
public import J2.Check.Monic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int

/-! # Eisenstein at two for five times the reciprocal complementary coefficient -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

open Check.Packed Good IsLocalRing

def coefficients : List ℤ := [38593750,30875000,9100000,1137500,43750,-700,40,-4]

theorem get_coeff (l : List ℤ) (i : ℕ) :
    (monicVal (X : ℤ[X]) l).coeff i = (l ++ [1])[i]?.getD 0 := by
  induction l generalizing i with
  | nil => cases i <;> simp [monicVal,coeff_one]
  | cons t l ih =>
    rw [monicVal,← C_eq_intCast]
    cases i with
    | zero => simp
    | succ i => rw [coeff_add,coeff_X_mul,ih,coeff_C]; simp

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) coefficients) := by
  obtain ⟨hm,hd⟩ := monic_degree coefficients
  change (monicVal (X : ℤ[X]) coefficients).natDegree = 8 at hd
  have hh := degree_eq_natDegree hm.ne_zero
  rw [hd] at hh
  have hp : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [hh,Nat.cast_lt] at hi
    rw [Ideal.mem_span_singleton,get_coeff]
    interval_cases i <;> decide
  · rw [hh]
    norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,get_coeff]
    decide

theorem place [CharZero K] {p r : ℕ} (hp : Nat.Prime p) (hn : ¬p ∣ 5)
    (hr : monicVal (↑(5*r:ℕ) : ZMod p) coefficients = 0) (he : octic w = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) p ∧ Red A w r := by
  refine at_prime hp hn irreducible ?_ hr
  norm_num [coefficients,monicVal]
  unfold octic at he
  linear_combination 78125 * he

theorem Linear.specialize [CharZero K] [IsAlgClosed K] (d : Linear f a)
    (h : Pair P Q f J) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 71 ∧ Red A (1+a⁻¹) 8 := by
  obtain ⟨A,ha,hr⟩ := place (p := 71) (r := 7) (by decide) (by decide) (by decide +kernel)
    (d.octic_zero h)
  exact ⟨A,ha,by norm_num at hr; convert (Red.one A).add hr using 1; norm_num⟩

end J2.SevenPair
