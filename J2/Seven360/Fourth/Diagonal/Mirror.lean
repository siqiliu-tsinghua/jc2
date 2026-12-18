module

public import J2.Seven360.Fourth.Diagonal.Eliminate

/-! # Recovering polynomial identities from the reversed diagonals -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


theorem drop_at (h : (drop n (X:K[X]))^i*drop n P = 0) (hj : j+i < n) :
    P.coeff j = 0 := by
  rw [← map_pow,← map_mul,drop,vanish] at h
  exact (coeff_X_pow_mul ..).symm.trans (X_pow_dvd_iff.mp h _ hj)

theorem mirror (hd : P.natDegree ≤ m)
    (h : (drop n (X:K[X]))^i*drop n (reflect m P) = 0) (hj : m+i < n) :
    P = 0 := by
  ext j
  rw [coeff_zero]
  by_cases hl : j ≤ m
  · have he := drop_at (j := m-j) h (by omega)
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hl] at he
    exact he
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem constant_mirror (hd : P.natDegree ≤ m)
    (h : (drop n (X:K[X]))^i*drop n (reflect m P) = 0) (hj : m+i ≤ n) :
    P.natDegree ≤ 0 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj'
  by_cases hl : j ≤ m
  · have he := drop_at (j := m-j) h (by omega)
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hl] at he
    exact he
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem extend (hd : P.natDegree ≤ m) :
    reflect (m+1) P = X*reflect m P := by
  have hh := reflect_mul P (1:K[X]) hd (show (1:K[X]).natDegree ≤ 1 by simp)
  rw [mul_one,← C_1,reflect_C,map_one,one_mul,pow_one,mul_comm] at hh
  exact hh

theorem reflect_one (a : K) : reflect 1 (X+C a) = 1+X*C a := by
  rw [reflect_add,← pow_one (X:K[X]),reflect_monomial,reflect_C]
  rw [revAt_le le_rfl,Nat.sub_self,pow_zero,pow_one,mul_comm (C _)]

abbrev image (m : ℕ) (P : K[X]) : Tr K 10 := drop 10 (reflect m P)

abbrev scalar (a : K) : Tr K 10 := drop 10 (C a)

abbrev ind (K : Type*) [Field K] : Tr K 10 := drop 10 (X:K[X])

theorem unit_scalar (ha : a ≠ 0) : IsUnit (scalar a) := (ha.isUnit.map C).map (drop 10)

end Diagonal

end Fourth

end J2.Seven360
