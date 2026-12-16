module

public import J2.MixedRows.Angle
public import J2.FiveRows.Third

/-! # The initial square at the prime over 103 -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {a : K}

def roots : ℕ → List ℕ
  | 1 => [1,41]
  | 2 => [1,82,26]
  | 3 => [1,20,37,12]
  | 4 => [1,61,81,63,0]
  | 5 => [1,102,55,75,57]
  | 6 => [1,40,62,62,8,61]
  | 7 => [1,81,102,38,0,66,56]
  | 8 => [1,19,72,17,33,9,55]
  | 9 => [1,80,76,37,65,4,22,86,78,66]
  | 10 => [55,8,44,73,96,90,37,23,47,17,1,15,4,88,20]
  | _ => []

def start (r k : ℕ) := (roots r)[k]?.getD 0

theorem outside (h : Rows T) (hc : ¬cell r k 0 = true) (hn : (roots r).length ≤ k) :
    Red O (T r k 0) (start r k) := by
  have he : T r k 0 = 0 := not_ne_iff.mp fun ht => hc (h.sparse r k 0 (fun _ => by decide) ht)
  rw [he,start,List.getElem?_eq_none hn]
  simpa using Red.zero O

theorem angle_coeff [CharP K 103] (k : ℕ) : (angle (40 : K)).coeff k = (start 4 k : K) := by
  have hc : (103 : K[X]) = 0 := by
    rw [← map_ofNat (C : K →+* K[X]) 103,show (103 : K) = 0 by
      exact (CharP.cast_eq_zero_iff K 103 103).mpr dvd_rfl,map_zero]
  have he : angle (40 : K) = 1+C 61*X^1+C 81*X^2+C 63*X^3 := by
    unfold angle
    norm_num only [map_ofNat]
    linear_combination -(X+X^3)*hc
  rw [he,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_one]
  by_cases hk : k < 5
  · interval_cases k <;> norm_num [start,roots]
  simp only [start,List.getElem?_eq_none (show (roots 4).length ≤ k by change 5 ≤ k; omega)]
  simp [show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega]

theorem Sheet.initialP [CharP (ResidueField O) 103] (h : Sheet T (angle a) 1) (ha : Red O a 40) :
    ∀ k, Red O (T 8 k 0) (start 8 k) := by
  intro k
  by_cases hk : k ≤ 6
  · let F : Series K := fun i _ => (angle a).coeff i
    have ht : ∀ i, Red O (F i 0) (start 4 i) := fun i => by
      rw [← angle_coeff]
      exact (angle_red ha).coeff i
    apply FiveRows.red_square (p := 103) ht _ (by decide +kernel) hk
    rw [h.first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (angle a).coeff i*(angle a).coeff j)]
    simp only [FiveTable.square,Fold.row,Fold.coeffs,Int.cast_one,one_mul,Nat.zero_add,
      Finset.sum_range_one,F]
  exact outside h.toRows (by rw [cell_spec]; omega) (by change 7 ≤ k; omega)

def last (n : ℕ) := if n ≤ 4 then n else n-1

structure Initial (O : ValuationSubring K) (T : Board K) : Prop where
  first : ∀ k, Red O (T 8 k 0) (start 8 k)
  second : ∀ k, Red O (T 9 k 0) (start 9 k)
  approx : ∀ r, 0 < r → r ≤ 7 → ∀ k, Red O (T r k 0) (start r k)

theorem Sheet.initial [CharP (ResidueField O) 103] (h : Sheet T (angle a) 1) (ha : Red O a 40) :
    Initial O T := by
  have hp := h.initialP ha
  have h₀ : T 8 0 0 = 1 := by
    rw [h.first,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.base,one_pow,one_pow]
  have hg : Head (k := 9) 8 12 (T 8) (T 9) := by
    refine ⟨h₀,?_,fun k _ => by rw [h.fg k 0,ite_eq_right (by omega)]⟩
    rw [h.second,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.base,one_pow,one_pow]
  refine ⟨hp,?_,?_⟩
  · intro k
    by_cases hk : k ≤ 9
    · exact hg.reduce (p := 103) (by decide) (by decide) le_rfl
        (fun i _ => hp i) rfl (by decide +kernel) _ hk
    exact outside h.toRows (by rw [cell_spec]; omega) (by change 10 ≤ k; omega)
  intro r hr hr' k
  by_cases hk : k ≤ last r
  · have ht : 6*last r < Sixteen.precision r := by
      unfold Sixteen.precision last
      split <;> omega
    have hu := log_head (k := last r) (r := r) (s := 8)
      ((h.low r hr hr').trans (one_pow r)) h₀
      (fun i hi => h.moments r hr hr' _ 0 (by omega))
    exact hu.reduce (p := 103) (by decide) (by unfold last; split <;> omega) le_rfl
      (fun i _ => hp i) (by interval_cases r <;> rfl) (by interval_cases r <;> decide +kernel) _ hk
  unfold last at hk
  split at hk
  all_goals
    exact outside h.toRows (by rw [cell_spec]; unfold Sixteen.precision; omega) (by
      interval_cases r <;> norm_num [roots] <;> omega)

end J2.MixedRows
