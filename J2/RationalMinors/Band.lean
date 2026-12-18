module

public import J2.Minors.Weights

/-! # The first nonzero anti-diagonal after a distinguished leading entry -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors
open scoped Classical

open Matrix

variable {K : Type*} [Field K] {M : ℕ → K[X]} {n a b : ℕ}

/-- A principal block has an isolated corner and an anti-triangular remainder
at the first order where one of the higher moments is nonzero. -/
theorem first_band (hab : a+1 < b) (h₀ : X^a ∣ M 0) (ha : (M 0).coeff a ≠ 0)
    (hb : ∀ j, 0 < j → j ≤ 2*n → X^b ∣ M j)
    (hv : ∀ j, 2 ≤ j → j < n+1 → (M j).coeff b = 0)
    (hn : (M (n+1)).coeff b ≠ 0) :
    X^(a+n*b) ∣ (principal M (n+1)).det ∧
      (principal M (n+1)).det.coeff (a+n*b) ≠ 0 := by
  let r : Fin (n+1) → ℕ := fun i => if i = 0 then a else a+1
  let s : Fin (n+1) → ℕ := fun i => if i = 0 then 0 else b-(a+1)
  let A := Matrix.of fun i j => (M (i.val+j.val)).coeff (r i+s j)
  have ht (i j : Fin (n+1)) : At (r i+s j) (principal M (n+1) i j) (A i j) := by
    have hd : X^(r i+s j) ∣ M (i.val+j.val) := by
      by_cases he : i.val+j.val = 0
      · obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by simp only [Fin.ext_iff,Fin.val_zero]; omega
        simpa only [r,s,ite_true,Fin.val_zero,add_zero] using h₀
      exact (pow_dvd_pow X (by unfold r s; split_ifs <;> omega : r i+s j ≤ b)).trans
        (hb _ (by omega) (by omega))
    obtain ⟨W,hw⟩ := hd
    refine ⟨W,hw,?_⟩
    change W.eval 0 = (M (i.val+j.val)).coeff (r i+s j)
    rw [hw]
    simpa only [zero_add,coeff_zero_eq_eval_zero] using (coeff_X_pow_mul W (r i+s j) 0).symm
  have h := At.det ht
  have he : (∑ i,r i)+(∑ j,s j) = a+n*b := by
    simp [Fin.sum_univ_succ,r,s]
    have ht : n*(a+1)+n*(b-(a+1)) = n*b := by rw [← mul_add,Nat.add_sub_of_le hab.le]
    omega
  rw [he] at h
  refine ⟨?_,h.coeff.trans_ne ?_⟩
  · obtain ⟨g,hg,_⟩ := h
    exact ⟨g,hg⟩
  have hnz (i : Fin (n+1)) (hi : i ≠ 0) : A i 0 = 0 := by
    simp only [A,r,s,of_apply,Fin.val_zero,add_zero,ite_eq_right hi,ite_true]
    simp only [Ne,Fin.ext_iff,Fin.val_zero] at hi
    exact X_pow_dvd_iff.mp (hb i.val (by omega) (by omega)) _ hab
  let U := A.submatrix Fin.succ Fin.succ
  have hU (i j : Fin n) : U i j = (M (i.val+1+(j.val+1))).coeff b := by
    simp only [U,A,r,s,submatrix_apply,of_apply,Fin.succ_ne_zero,ite_false,Fin.val_succ,
      Nat.add_sub_of_le hab.le]
  have hu : (U.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change U i (Fin.rev j) = 0
    rw [hU,Fin.val_rev]
    exact hv _ (by omega) (by omega)
  have hd : (U.submatrix id Fin.revPerm).det ≠ 0 := by
    rw [det_of_isLowerTriangular _ hu]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    change U i (Fin.rev i) ≠ 0
    rw [hU,Fin.val_rev,show i.val+1+(n-(i.val+1)+1) = n+1 by omega]
    exact hn
  rw [Matrix.det_permute'] at hd
  rw [det_succ_column_zero,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have hA : A 0 0 ≠ 0 := by simpa [A,r,s] using ha
    simpa only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero] using
      mul_ne_zero hA (right_ne_zero_of_mul hd)
  intro i _ hi
  rw [hnz i hi,mul_zero,zero_mul]

end J2.RationalMinors
