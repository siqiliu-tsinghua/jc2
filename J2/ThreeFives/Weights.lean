module

public import J2.ThreeFives.Remove

/-! # Quadratic convolution weights for the three low columns -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

abbrev Weight := ℕ → ℕ → ℤ

def weightA (r : ℕ) : Weight := fun j k =>
  20*(r:ℤ)^2-18*r*k+4*(r*k^2-((r:ℤ)-1)*j*k)

def weightB (r : ℕ) : Weight := fun j k =>
  6*(r:ℤ)^2-5*r*k+(r*k^2-((r:ℤ)-1)*j*k)

def weightC : Weight := fun _ k => k

def column {R : Type*} [CommRing R] (w : Weight) (f : Polynomial R) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), (w j (i-j):R)*f.coeff j*f.coeff (i-j)

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

theorem product_coeff (f g : Polynomial K) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j*g.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k)]

theorem curvature_coeff (r : ℕ) (f : Polynomial K) (i : ℕ) :
    (curvature r f).coeff i = (r:K)*(f*D (D f)).coeff i-
      ((r:K)-1)*(D f*D f).coeff i := by
  rw [curvature,coeff_sub,mul_assoc,coeff_natCast_mul,sub_mul,one_mul,
    coeff_sub,coeff_natCast_mul,sub_mul,one_mul,pow_two]

theorem columnA (r : ℕ) (f : Polynomial K) (i : ℕ) :
    (partA r f).coeff i = column (weightA r) f i := by
  rw [partA,coeff_add,coeff_sub,coeff_ofNat_mul,curvature_coeff,
    mul_assoc 20,pow_two,mul_assoc,coeff_ofNat_mul,coeff_natCast_mul,coeff_natCast_mul,
    pow_two,mul_assoc _ f,mul_assoc,coeff_ofNat_mul,coeff_natCast_mul]
  simp only [product_coeff,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,column]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [GD.radial_coeff,weightA]
  push_cast
  ring

theorem columnB (r : ℕ) (f : Polynomial K) (i : ℕ) :
    (partB r f).coeff i = column (weightB r) f i := by
  rw [partB,coeff_add,coeff_sub,curvature_coeff,
    mul_assoc 6,pow_two,mul_assoc,coeff_ofNat_mul,coeff_natCast_mul,coeff_natCast_mul,
    pow_two,mul_assoc _ f,mul_assoc,coeff_ofNat_mul,coeff_natCast_mul]
  simp only [product_coeff,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,column]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [GD.radial_coeff,weightB]
  push_cast
  ring

theorem columnC (f : Polynomial K) (i : ℕ) :
    (f*D f).coeff i = column weightC f i := by
  rw [product_coeff,column]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GD.radial_coeff,weightC,Int.cast_natCast]
  ring

end J2.ThreeFives
