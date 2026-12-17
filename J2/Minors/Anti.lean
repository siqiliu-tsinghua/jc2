module

public import J2.Minors.Leading
public import J2.Minors.Translate
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Leading coefficient with an invertible antidiagonal -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Hankel

variable {K : Type*} [Field K] {M : ℕ → K[X]} {m n : ℕ}

theorem anti_leading (ha : ∀ i, i ≤ 2*m → At n (M i) ((M i).coeff n))
    (hz : ∀ i, m < i → i ≤ 2*m → (M i).coeff n = 0)
    (hn : (M m).coeff n ≠ 0) :
    (block M (Fin.val : Fin (m+1) → ℕ) Fin.val).det.coeff ((m+1)*n) ≠ 0 := by
  let A := Matrix.of fun r s : Fin (m+1) => (M (r.val+s.val)).coeff n
  have ht : (A.submatrix id Fin.revPerm).IsUpperTriangular := by
    intro i j hij
    change (M (i.val+(Fin.rev j).val)).coeff n = 0
    rw [Fin.val_rev]
    apply hz <;> simp only [id_eq] at hij <;> omega
  have hA : A.det ≠ 0 := by
    intro he
    have hv := Matrix.det_permute' Fin.revPerm A
    rw [he,mul_zero,Matrix.det_of_isUpperTriangular ht] at hv
    refine Finset.prod_ne_zero_iff.mpr ?_ hv
    intro i _
    change (M (i.val+(Fin.rev i).val)).coeff n ≠ 0
    rw [Fin.val_rev,show i.val+(m+1-(i.val+1)) = m by omega]
    exact hn
  have hh := At.det (A := block M (Fin.val : Fin (m+1) → ℕ) Fin.val) (G := A)
    (r := fun _ => n) (s := fun _ => 0) (fun i j => ha (i.val+j.val) (by omega))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero] at hh
  exact hh.coeff.trans_ne hA

end J2.Minors
