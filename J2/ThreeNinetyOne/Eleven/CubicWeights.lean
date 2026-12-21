module

public import J2.ThreeNinetyOne.Eleven.Cubic

/-! # The first two nonzero rows of the cubic gap -/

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


def window (i : ℕ) (a : ℕ × ℕ) := if size a ≤ i then entry 481 i a else 0

def row23 := window 47
def row24 (a : ℕ × ℕ) := window 47 a + window 48 a

def order7 (n : ℕ) := if 49 ∣ n then 2 else if 7 ∣ n then 1 else 0

def leading (n : ℕ) := (n / 7^order7 n) % 7

def early23 (a : ℕ × ℕ) : ℕ :=
  if a = (1,0) then 3 else if a = (1,7) then 4 else
  if a = (7,3) then 1 else if a = (10,1) then 2 else 0

def early24 (a : ℕ × ℕ) : ℕ :=
  if a = (0,1) then 3 else if a = (0,8) then 4 else
  if a = (9,2) then 3 else if a = (12,0) then 5 else 0

def weight7 (c : ℕ × ℕ → ℕ) (a : ℕ × ℕ) := 21*order7 (c a)+size a

def leadingRow (c : ℕ × ℕ → ℕ) (w : ℕ) (a : ℕ × ℕ) :=
  if weight7 c a = w then leading (c a) else 0

set_option maxHeartbeats 2200000 in
theorem low_orders :
    ∀ i ∈ Finset.Icc 23 48, ∀ a ∈ triangle 22, 7 ∣ entry 481 i a := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem row_orders :
    ∀ a ∈ triangle 24,
      (23 ≤ weight7 row23 a ∧ leadingRow row23 23 a = early23 a) ∧
      (24 ≤ weight7 row24 a ∧ leadingRow row24 24 a = early24 a) := by decide +kernel

theorem slots23 (a : ℕ × ℕ) (_ha : a ∈ triangle 48) :
    23 ≤ weight7 row23 a ∧ leadingRow row23 23 a = early23 a := by
  by_cases h : a ∈ triangle 24
  · exact (row_orders a h).1
  rw [mem_triangle] at h
  have he : 23 < weight7 row23 a := by unfold weight7; omega
  have ne (u : ℕ × ℕ) (hu : size u ≤ 24) : a ≠ u := by rintro rfl; contradiction
  simp only [he.le,leadingRow,ite_eq_right he.ne',early23,ite_eq_right (ne (1,0) (by decide)),
    ite_eq_right (ne (1,7) (by decide)),ite_eq_right (ne (7,3) (by decide)),
    ite_eq_right (ne (10,1) (by decide)),and_self,eq_self]

theorem slots24 (a : ℕ × ℕ) (_ha : a ∈ triangle 48) :
    24 ≤ weight7 row24 a ∧ leadingRow row24 24 a = early24 a := by
  by_cases h : a ∈ triangle 24
  · exact (row_orders a h).2
  rw [mem_triangle] at h
  have he : 24 < weight7 row24 a := by unfold weight7; omega
  have ne (u : ℕ × ℕ) (hu : size u ≤ 24) : a ≠ u := by rintro rfl; contradiction
  simp only [he.le,leadingRow,ite_eq_right he.ne',early24,ite_eq_right (ne (0,1) (by decide)),
    ite_eq_right (ne (0,8) (by decide)),ite_eq_right (ne (9,2) (by decide)),
    ite_eq_right (ne (12,0) (by decide)),and_self,eq_self]

def expand (p q : K) (c : ℕ × ℕ → ℕ) :=
  ∑ a ∈ triangle 48, (c a:K)*p^a.1*q^a.2

theorem expand_window (p q : K) (hi : i ≤ 48) :
    expand p q (window i) = (cubic p q^481).coeff i := by
  have hm : triangle i ⊆ triangle 48 :=
    fun a ha => (mem_triangle a).mpr (((mem_triangle a).mp ha).trans hi)
  rw [cubic_coeff p q (by omega),expand,← Finset.sum_subset hm (by
    intro a _ ha
    rw [mem_triangle] at ha
    simp only [window,ite_eq_right ha,Nat.cast_zero,zero_mul])]
  exact Finset.sum_congr rfl fun a ha => by rw [window,ite_eq_left ((mem_triangle a).mp ha)]

theorem expand_both (p q : K) :
    expand p q row24 = (cubic p q^481).coeff 47 + (cubic p q^481).coeff 48 := by
  rw [← expand_window p q (by decide : 47 ≤ 48),← expand_window p q (le_refl 48)]
  simp only [expand,row24,Nat.cast_add,add_mul,Finset.sum_add_distrib]

end DoublePlus

end J2.ThreeNinetyOne.Eleven
