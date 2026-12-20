module

public import J2.Minors.Reflect
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # When principal Hankel minors force a geometric progression of moments -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue MomentOrder Moment

variable {K : Type*} [Field K] {M : ℕ → K[X]} {t : K[X]} {n i h m k d N γ E F : ℕ}
    {P Q R : Plane K} {T : ℕ → Plane K} {c : ℤ}

def principalDet (M : ℕ → K[X]) (n : ℕ) :=
  (block M (Fin.val : Fin n → ℕ) Fin.val).det

theorem first_ratio (h : (M 0).natDegree ≤ i)
    (h₀ : X^i ∣ M 0) (hne : M 0 ≠ 0) (h₁ : X^(i+k) ∣ M 1) :
    ∃ t : K[X], X^k ∣ t ∧ M 1 = M 0*t := by
  have he : M 0 = X^i*C ((M 0).coeff i) := by
    rw [mul_comm,C_mul_X_pow_eq_monomial]
    ext j
    rw [coeff_monomial]
    split
    · subst j; rfl
    rcases lt_or_ge j i with hi|hi
    · exact X_pow_dvd_iff.mp h₀ j hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hn : (M 0).coeff i ≠ 0 := by intro hh; simp [hh] at he; exact hne he
  obtain ⟨q,hq⟩ := h₁
  refine ⟨X^k*(C ((M 0).coeff i)⁻¹*q),dvd_mul_right _ _,?_⟩
  conv_rhs => lhs; rw [he]
  rw [hq,pow_add]
  have hC : C ((M 0).coeff i)*C ((M 0).coeff i)⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  linear_combination -X^i*X^k*q*hC

theorem progression {t : K[X]} (h₀ : X^i ∣ M 0) (ht : X^k ∣ t) (j : ℕ) :
    X^(i+k*j) ∣ M 0*t^j := by
  rw [pow_add,pow_mul]
  exact mul_dvd_mul h₀ (pow_dvd_pow_of_dvd ht _)

/-- Subtract a multiple of the first row from each other row. Reversing the
remaining columns makes the first discrepancy the diagonal of a triangle. -/
theorem principal_identity (hprev : ∀ j < n+1, M j = M 0*t^j) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : K[X])*principalDet M (n+1) =
      M 0*(M (n+1)-M 0*t^(n+1))^n := by
  let A := block M (Fin.val : Fin (n+1) → ℕ) Fin.val
  let L : Matrix (Fin (n+1)) (Fin (n+1)) K[X] :=
    1 - Matrix.of (fun r s => if s = 0 ∧ r ≠ 0 then t^r.val else 0)
  have hl : L.IsLowerTriangular := by
    intro r s hrs
    change r < s at hrs
    have hn : s ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hrs)
    simp [L,hrs.ne,hn]
  have he : L.det = 1 := by
    rw [det_of_isLowerTriangular _ hl]
    simp [L]
  let B := L*A
  have hb (r s : Fin (n+1)) : B r s =
      M (r.val+s.val) - if r = 0 then 0 else t^r.val*M s.val := by
    dsimp only [B,L]
    rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
    by_cases hr : r = 0
    · simp [A,block,hr]
    simp [A,block,hr,ite_mul]
  have hv : principalDet M (n+1) = M 0*(B.submatrix Fin.succ Fin.succ).det := by
    change A.det = _
    rw [← one_mul A.det,← he,← det_mul]
    change B.det = _
    rw [det_succ_column_zero,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [hb]
    intro r _ hr
    rw [hb,ite_eq_right hr,Fin.val_zero,add_zero,hprev _ r.isLt,mul_comm (M 0),sub_self,mul_zero,zero_mul]
  let C' := B.submatrix Fin.succ Fin.succ
  have ht : (C'.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro r s hrs
    change r < s at hrs
    change B r.succ (Fin.rev s).succ = _
    rw [hb,ite_eq_right (Fin.succ_ne_zero _),Fin.val_succ,Fin.val_succ,Fin.val_rev,
      hprev _ (by omega),hprev (n-(s.val+1)+1) (by omega),pow_add]
    ring
  have ht' : (C'.submatrix id Fin.revPerm).det = (M (n+1)-M 0*t^(n+1))^n := by
    rw [det_of_isLowerTriangular _ ht]
    have hdiag (r : Fin n) :
        C'.submatrix id Fin.revPerm r r = M (n+1)-M 0*t^(n+1) := by
      change B r.succ (Fin.rev r).succ = _
      rw [hb,ite_eq_right (Fin.succ_ne_zero _),Fin.val_succ,Fin.val_succ,Fin.val_rev,
        show r.val+1+(n-(r.val+1)+1) = n+1 by omega,hprev (n-(r.val+1)+1) (by omega),
        mul_left_comm,← pow_add,show r.val+1+(n-(r.val+1)+1) = n+1 by omega]
    simp_rw [hdiag]
    simp
  rw [hv,mul_left_comm,← ht',Matrix.det_permute']

theorem principal_step (ha : M 0 ≠ 0)
    (hprev : ∀ j < n+1, M j = M 0*t^j)
    (hd : (principalDet M (n+1)).natDegree < i+n*k)
    (h₀ : X^i ∣ M 0) (hw : X^k ∣ M (n+1)-M 0*t^(n+1)) :
    M (n+1) = M 0*t^(n+1) := by
  have heq := principal_identity hprev
  have hh : X^(i+n*k) ∣ M 0*(M (n+1)-M 0*t^(n+1))^n := by
    rw [pow_add,mul_comm n k,pow_mul]
    exact mul_dvd_mul h₀ (pow_dvd_pow_of_dvd hw _)
  by_contra hn
  have hne := mul_ne_zero ha (pow_ne_zero n (sub_ne_zero.mpr hn))
  have hl' := natDegree_le_of_dvd hh hne
  rw [natDegree_X_pow,← heq] at hl'
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with hh|hh <;>
    simp [hh] at hl' <;> omega

theorem principal_indices (n : ℕ) :
    (∑ r : Fin (n+1), r.val)+(∑ s : Fin (n+1), s.val) = (n+1)*n := by
  conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => i.val)]
  rw [← Finset.sum_add_distrib]
  have hh (r : Fin (n+1)) : r.val+(Fin.revPerm r).val = n := by
    change r.val+(Fin.rev r).val = n
    rw [Fin.val_rev]
    omega
  simp_rw [hh]
  simp

theorem principal_degree [CharZero K] [IsAlgClosed K]
    (t : Residue.Table P Q R m n γ)
    (u : ∀ j, Residue.Table P (y K^j*Q) (T j) m (j+n) γ)
    (hm : 0 < m) (hw : k+(m-1)*γ = n*γ)
    (hs : Ratio (invert γ m P) (invert γ n Q) E F c) (hc : c*m ≤ E)
    (he : h*k+((∑ r : Fin h, r.val)+(∑ s : Fin h, s.val))*γ = N)
    (hh : ((h:ℤ)*E+N-d-1-h*F)*m < (h:ℤ)*h*E) :
    (principalDet (forward T m) h).natDegree ≤ d := by
  have hd : (principalDet (forward T m) h).natDegree ≤ N := by
    rw [principalDet,det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    let A := block (forward T m) (Fin.val : Fin h → ℕ) Fin.val
    have hp : (∏ r, A (σ r) r).natDegree ≤ N := by
      apply (natDegree_prod_le _ _).trans
      refine (Finset.sum_le_sum (g := fun r => k+((σ r).val+r.val)*γ) ?_).trans ?_
      · intro r _
        exact (reflect_entry (u _) (k := k+((σ r).val+r.val)*γ) (by simp only [Nat.add_mul]; omega)).1
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,Equiv.sum_comp]
      simpa using he.le
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hp
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hn : i ≤ N
  · refine ceiling t u hm hw hs hc (d := h) (fun r => r.isLt.le) (fun s => s.isLt.le)
      (j := N-i) (by rw [he]; omega) ?_
    have ht := mul_le_mul_of_nonneg_right
      (show (h:ℤ)*E+↑(N-i:ℕ)-h*F ≤ (h:ℤ)*E+N-d-1-h*F by omega)
      (show (0:ℤ) ≤ m by omega)
    exact ht.trans_lt hh
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))

end J2.Minors
