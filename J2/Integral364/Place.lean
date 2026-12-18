module

public import J2.Integral364.Invariant
public import J2.Check.Monic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int

/-! # A place of the quadratic subfield distinguishes the two squared centers -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

open Check.Packed Good IsLocalRing

private theorem irreducible : Irreducible (monicVal (X : ℤ[X]) [2,0]) := by
  obtain ⟨hm,hd⟩ := monic_degree [2,0]
  change (monicVal (X : ℤ[X]) [2,0]).natDegree = 2 at hd
  have hh := degree_eq_natDegree hm.ne_zero
  rw [hd] at hh
  have hp : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  apply Polynomial.irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro i hi
    rw [hh,Nat.cast_lt] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> norm_num [monicVal,coeff_add,coeff_X_mul]
  · rw [hh]; norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [monicVal,coeff_add]

def angleUnit (v : K) : Prop :=
  ∀ R : ValuationSubring K, CharP (ResidueField R) 19 →
    ∃ t : ResidueField R, Red R v t ∧ t ≠ 0

omit [CharZero K] in
theorem angleUnit.divide (hu : angleUnit u) (hv : angleUnit v) : angleUnit (u/v) := by
  intro R hR
  obtain ⟨s,hs,hs'⟩ := hu R hR
  obtain ⟨t,ht,ht'⟩ := hv R hR
  rw [div_eq_mul_inv]
  exact ⟨_,hs.mul (ht.inv ht'),mul_ne_zero hs' (inv_ne_zero ht')⟩

omit [CharZero K] in
theorem angleUnit.fourth (hu : angleUnit (-(u^4))) : angleUnit u := by
  intro R hR
  obtain ⟨s,hs,hs'⟩ := hu R hR
  replace hs := hs.neg
  rw [neg_neg] at hs
  obtain ⟨t,ht,he⟩ := hs.root (by decide)
  refine ⟨t,ht,fun h => hs' ?_⟩
  simpa [h] using he.symm

theorem place (hx : u^2+2 = 0) :
    ∃ R : ValuationSubring K, CharP (ResidueField R) 19 ∧ Red R u 6 := by
  have hv : monicVal u [2,0] = 0 := by
    norm_num [monicVal]
    linear_combination hx
  rw [← monic_eval] at hv
  have hh := over_root (by decide : Nat.Prime 19) (monic_degree _).1 irreducible hv
    (a := 6) (by rw [monic_eval]; decide +kernel)
  simpa using hh

theorem units_differ (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 338*(a*b)^2-156*(a*b)*(a+b)^2+19*(a+b)^4 = 0) :
    ¬angleUnit (a/b) := by
  intro hu
  let x := a/b
  let y := (19*(x+x⁻¹)-40)/13
  have hy : y^2+2 = 0 := by
    dsimp only [y,x]
    field_simp
    linear_combination 19*h
  obtain ⟨R,hR,hr⟩ := place hy
  obtain ⟨t,ht,ht'⟩ := hu R hR
  have he : 19*(x+x⁻¹) = 40+13*y := by unfold y; ring
  have hc := ((Red.ofNat R 19).mul (ht.add (ht.inv ht'))).eq
    ((Red.ofNat R 40).add ((Red.ofNat R 13).mul hr)) he
  have hz : (19:ResidueField R) = 0 := CharP.cast_eq_zero _ 19
  apply unit19 (K := ResidueField R) 118 (by decide)
  rw [hz,zero_mul] at hc
  linear_combination -hc

end J2.Integral364
