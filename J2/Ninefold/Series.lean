module

public import J2.Ninefold.Root

/-! # The integral representatives of the two square-root jets -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD

variable {R : Type*} [CommRing R] {n i : ℕ} {P Q U : Polynomial R} {a b : ℕ → ℤ}

def conv (a b : ℕ → ℤ) (i : ℕ) :=
  ((List.range (i+1)).map (fun j => a j*b (i-j))).sum

def series (a : ℕ → ℤ) : Polynomial R :=
  ∑ i ∈ Finset.range 22, C (a i:R)*X^i

def Rows (P : Polynomial R) (a : ℕ → ℤ) :=
  ∀ i : ℕ, i < 22 → P.coeff i = (a i:R)

theorem coeff_series (a : ℕ → ℤ) : Rows (series a : Polynomial R) a := by
  intro i hi
  simp [series,finsetSum_coeff,hi]

theorem Rows.mul (hp : Rows P a) (hq : Rows Q b) : Rows (P*Q) (conv a b) := by
  intro i hi
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*Q.coeff k),conv,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hp _ (by omega),hq _ (by omega),Int.cast_mul]

def kEight : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 10
  | 6 => 2
  | 7 => 9
  | 8 => 6
  | 9 => 8
  | _ => 0

def kFive : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => 2
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 10
  | 7 => 1
  | 8 => 3
  | 11 => -1
  | 12 => -5
  | 13 => -2
  | 14 => -8
  | 15 => -9
  | 16 => -10
  | 17 => -10
  | 18 => -1
  | 19 => -3
  | _ => 0

def square := conv kFive kFive
def cube := conv square kFive

theorem sq_rows : Rows ((series kFive : Polynomial R)^2) square := by
  rw [sq]; exact (coeff_series kFive).mul (coeff_series kFive)

theorem cube_rows : Rows ((series kFive : Polynomial R)^3) cube := by
  rw [pow_succ]; exact sq_rows.mul (coeff_series kFive)

theorem high_square (hi : 10 ≤ i) (hl : i < 22) :
    square i = 11*(square i/11) := by
  have hh : ∀ j : Fin 22, 10 ≤ j.val → square j.val = 11*(square j.val/11) := by
    decide +kernel
  exact hh ⟨i,hl⟩ hi

theorem high_cube (hi : 14 ≤ i) (hl : i < 22) :
    cube i = 11*(cube i/11) := by
  have hh : ∀ j : Fin 22, 14 ≤ j.val → cube j.val = 11*(cube j.val/11) := by
    decide +kernel
  exact hh ⟨i,hl⟩ hi

end J2.Ninefold
