module

public import J2.GD.Positive.Matching
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Rotational symmetry inherited by the positive part of a power -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {f g : K[X]} {r : K} {b m n : ℕ}

theorem rotation_fixed (h : ∀ i ≤ f.natDegree, ¬ b ∣ f.natDegree-i → f.coeff i = 0)
    (hr : r^b = 1) : f.scaleRoots r = f := by
  ext i
  rw [coeff_scaleRoots]
  by_cases hi : i ≤ f.natDegree
  · by_cases hd : b ∣ f.natDegree-i
    · obtain ⟨t,ht⟩ := hd
      rw [ht,pow_mul,hr,one_pow,mul_one]
    rw [h i hi hd,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul]

/-- The top rows determining an approximate power also determine which
rotations fix the power, even if the root has an unspecified amplitude. -/
theorem power_rotation [CharZero K] (hn : 1 < n) (hm : 0 < m) (hd : f.natDegree = n*m)
    (hr : f.scaleRoots r = f)
    (he : ∀ j, (n-1)*m ≤ j → f.coeff j = (g^n).coeff j) :
    (g^n).natDegree = n*m ∧ (g^n).scaleRoots r = g^n := by
  have ht : (n-1)*m ≤ n*m := Nat.mul_le_mul_right _ (by omega)
  have hf : f ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    exact (Nat.mul_pos (by omega : 0 < n) hm).ne hd
  have hg : (g^n).natDegree = n*m := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [← he j (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    apply le_natDegree_of_ne_zero
    rw [← he _ ht,← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  have hgd := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) ((natDegree_pow _ _).symm.trans hg)
  refine ⟨hg,?_⟩
  rw [pow_scaleRoots_of_isReduced,eq_comm]
  apply power_unique (by omega) hgd hm
  have hpos : 0 < (n-1)*m := Nat.mul_pos (by omega) hm
  apply lt_of_le_of_lt (b := (n-1)*m-1) _ (by omega)
  rw [← pow_scaleRoots_of_isReduced]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have he' : (f.scaleRoots r).coeff j = f.coeff j := by rw [hr]
  rw [coeff_scaleRoots,hd] at he'
  rw [coeff_sub,coeff_scaleRoots,hg,← he j (by omega),he',sub_self]

end J2.GD
