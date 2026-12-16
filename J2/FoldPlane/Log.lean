module

public import J2.FoldPlane.Sparse

/-! # Translation formula for the logarithmic moment rows -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {F G S : Series K}

def spike (z : K) : Series K := fun k m => if k = 4 ∧ m = 4 then z else 0

def movedLog (n : ℕ) : Kernel ℤ := fun a b c d => logWeight 8 n a b (c+4) (d+4)

theorem spike_log (S F : Series K) (w : Kernel K) (k m : ℕ) (z : K) :
    Fold.row (S+spike z) F w k m = Fold.row S F w k m +
      if 4 ≤ k ∧ 4 ≤ m then w 4 4 (k-4) (m-4)*z*F (k-4) (m-4) else 0 := by
  simp only [Fold.row,Pi.add_apply,spike,mul_add,add_mul,Finset.sum_add_distrib,
    add_right_inj,mul_ite,mul_zero,ite_mul,zero_mul]
  by_cases ht : 4 ≤ k ∧ 4 ≤ m
  · rw [ite_eq_left ht,Finset.sum_eq_single_of_mem 4 (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_range.mpr (by omega)),ite_eq_left (by simp)]
      intro j _ hj
      simp [hj]
    intro i _ hi
    simp [hi]
  rw [ite_eq_right ht]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [ite_eq_right (by omega)]

theorem slide_log (S : Series K) (F A : Plane K) (n k m : ℕ) (z : K) :
    Fold.row S (tab (F+step z*(2*A))) (coeffs (logWeight 8 n)) k m =
      Fold.row S (tab F) (coeffs (logWeight 8 n)) k m +
      if 4 ≤ k ∧ 4 ≤ m then 2*z*Fold.row S (tab A) (coeffs (movedLog n)) (k-4) (m-4)
      else 0 := by
  have he (i j : ℕ) :
      tab (F+step z*(2*A)) i j = tab F i j +
        if 4 ≤ i ∧ 4 ≤ j then z*(2*tab A (i-4) (j-4)) else 0 := by
    rw [tab,entry_add,← tab,← tab,show step z*(2*A) = launch 4 z (2*A) by rfl,tab_launch]
    simp only [tab,show (2:Plane K) = C 2 by rw [map_ofNat],entry_scale]
  simp only [Fold.row,he,mul_add,Finset.sum_add_distrib,add_right_inj,mul_ite,mul_zero]
  split
  · rename_i ht
    simp only [Finset.mul_sum]
    symm
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro a ha ha'
      simp only [Finset.mem_range] at ha ha'
      omega
    · intro a ha ha'
      simp only [Finset.mem_range] at ha ha'
      exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (by omega)]
    intro a ha _
    simp only [Finset.mem_range] at ha
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro b hb hb'
      simp only [Finset.mem_range] at hb hb'
      omega
    · intro b hb hb'
      simp only [Finset.mem_range] at hb hb'
      rw [ite_eq_right (by omega)]
    intro b hb _
    simp only [Finset.mem_range] at hb
    rw [ite_eq_left (by omega),show k-a-4 = k-4-a by omega,show m-b-4 = m-4-b by omega]
    simp only [Fold.coeffs,movedLog,show k-4-a+4 = k-a by omega,show m-4-b+4 = m-b by omega]
    ring
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [ite_eq_right (by omega)]

theorem row_eq_low (h : Agree a P Q) (hm : m < a) (S : Series K) (w : Kernel K) (k : ℕ) :
    Fold.row S (tab P) w k m = Fold.row S (tab Q) w k m := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [tab,tab,h.entry_eq (by omega : m-j < a)]

end J2.FoldPlane
