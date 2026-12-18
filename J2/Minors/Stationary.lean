module

public import J2.Minors.RankOne

/-! # Infinitesimal translation leaves a principal Hankel determinant stationary -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Matrix Polynomial

variable {K : Type*} [Field K] {M : ℕ → K[X]} {n k : ℕ} {c : K}

private def prev (i : Fin n) : Fin n := ⟨i.val-1,by omega⟩

private def move (n : ℕ) (c : K) :=
  (1 : Matrix (Fin n) (Fin n) K[X]) -
    Matrix.of fun i j => if j = prev i then X*C (i.val*c) else 0

private theorem move_det (n : ℕ) (c : K) : (move n c).det = 1 := by
  have hl : (move n c).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hh : j ≠ prev i := by simp only [prev,Ne,Fin.ext_iff];omega
    simp [move,one_apply,h.ne,hh]
  rw [det_of_isLowerTriangular _ hl]
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : i = prev i
  · have he : i.val = 0 := by simp only [prev,Fin.ext_iff] at h;omega
    simp [move,he]
  simp [move,h]

private theorem left (A : Matrix (Fin n) (Fin n) K[X]) (c : K) (i j : Fin n) :
    (move n c * A) i j = A i j-X*(C (i.val*c)*A (prev i) j) := by
  rw [move,sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp [ite_mul,mul_assoc]

private theorem right (A : Matrix (Fin n) (Fin n) K[X]) (c : K) (i j : Fin n) :
    (A * (move n c)ᵀ) i j = A i j-X*(C (j.val*c)*A i (prev j)) := by
  rw [← transpose_apply (A * (move n c)ᵀ) j i,transpose_mul,transpose_transpose,left,transpose_apply,transpose_apply]

theorem stationary {A : Matrix (Fin n) (Fin n) K[X]}
    (ha : ∀ i j, (A i j).coeff 1 = 0) : A.det.coeff 1 = 0 := by
  rw [det_apply',finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro σ _
  have hv (s : Finset (Fin n)) : (∏ j ∈ s, A (σ j) j).coeff 1 = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l =>
          (A (σ i) i).coeff k*(∏ j ∈ s, A (σ j) j).coeff l)]
      simp [Finset.sum_range_succ,ha,ih]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
    simpa [e] using hv Finset.univ

theorem translate_stationary
    (hm : ∀ j : ℕ, (M j).coeff 1 = j*c*(M (j-1)).coeff 0) (n : ℕ) :
    (principalDet M n).coeff 1 = 0 := by
  let A := block M (Fin.val : Fin n → ℕ) Fin.val
  have he : (move n c * A * (move n c)ᵀ).det = principalDet M n := by
    rw [Matrix.det_mul,Matrix.det_mul,det_transpose,move_det,one_mul,mul_one]
    rfl
  rw [← he]
  apply stationary
  intro i j
  rw [right,left,left,coeff_sub,coeff_sub,coeff_X_mul,coeff_X_mul,coeff_C_mul,coeff_C_mul,
    coeff_sub,coeff_zero_eq_eval_zero (p := X*_)]
  simp only [eval_mul,eval_X,zero_mul,sub_zero,A,block,of_apply,hm,prev,Nat.cast_add]
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0 <;> simp [hi,hj]
  rw [show i.val-1+j.val = i.val+j.val-1 by omega]
  by_cases hj : j.val = 0
  · simp [hj]
  rw [show i.val+(j.val-1) = i.val+j.val-1 by omega]
  ring

theorem displaced (h₀ : ∀ j, X^k ∣ M j)
    (h₁ : ∀ j : ℕ, (M j).coeff (k+1) = j*c*(M (j-1)).coeff k) (n : ℕ) :
    (principalDet M n).coeff (k*n+1) = 0 := by
  choose L hl using h₀
  have he : block M (Fin.val : Fin n → ℕ) Fin.val =
      (X:K[X])^k • block L (Fin.val : Fin n → ℕ) Fin.val := by
    apply Matrix.ext
    intro i j
    exact hl _
  have hh : ∀ j, (L j).coeff 1 = (j:K)*c*(L (j-1)).coeff 0 := by
    intro j
    have ht := h₁ j
    rw [hl,hl,add_comm k 1,coeff_X_pow_mul,coeff_X_pow_mul'] at ht
    simpa using ht
  rw [principalDet,he,det_smul,Fintype.card_fin,← pow_mul,add_comm _ 1,
    coeff_X_pow_mul]
  exact translate_stationary hh _

end J2.Minors
