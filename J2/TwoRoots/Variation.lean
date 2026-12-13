module

public import J2.TwoRoots.Degree
public import J2.Univariate.ClockRoots

/-! # The first variation in §2.4

Work with N = J V Z to avoid division by V. Subtracting a multiple
of A² removes the only possible resonance of degree above one.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B D H N F : Polynomial K} {J u : K}

omit [CharZero K] in
theorem coeff_one_mul (p q : Polynomial K) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]
  simp [Finset.sum_range_succ]

theorem resonance (ha : 0 < A.natDegree) (hn : 1 < N.natDegree)
    (he : 2*N*derivative A-A*derivative N = F) (hd : F.natDegree ≤ A.natDegree) :
    2*A.natDegree = N.natDegree := by
  have hA : A ≠ 0 := by intro e; rw [e,natDegree_zero] at ha; contradiction
  have hN : N ≠ 0 := by intro e; rw [e,natDegree_zero] at hn; contradiction
  have h₁ : A.natDegree + (derivative N).natDegree =
      N.natDegree + (derivative A).natDegree := by rw [natDegree_derivative,natDegree_derivative]; omega
  have h₂ : F.natDegree < N.natDegree + (derivative A).natDegree := by
    rw [natDegree_derivative]; omega
  rw [mul_assoc] at he
  have ht := congrArg (fun p : Polynomial K => p.coeff (N.natDegree+(derivative A).natDegree)) he
  rw [coeff_sub,coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt h₂,coeff_mul_degree_add_degree,
    ← h₁,coeff_mul_degree_add_degree,leadingCoeff_derivative,leadingCoeff_derivative] at ht
  have hc : 2*(A.natDegree:K) = N.natDegree := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hA) (leadingCoeff_ne_zero.mpr hN))
    linear_combination ht
  exact_mod_cast hc

theorem trim (ha : 0 < A.natDegree) (ha₀ : A.coeff 0 = 0)
    (hn : N.coeff 0 = 0) (he : 2*N*derivative A-A*derivative N = F)
    (hd : F.natDegree ≤ A.natDegree) :
    ∃ Z : Polynomial K, Z.natDegree ≤ 1 ∧ Z.coeff 0 = 0 ∧
      2*Z*derivative A-A*derivative Z = F := by
  by_cases hl : N.natDegree ≤ 1
  · exact ⟨N,hl,hn,he⟩
  have hA : A ≠ 0 := by intro e; rw [e,natDegree_zero] at ha; contradiction
  have hN : N ≠ 0 := by intro e; rw [e,natDegree_zero] at hl; simp at hl
  have ht := resonance ha (by omega) he hd
  obtain ⟨b,hb⟩ := lower_natDegree (pow_ne_zero 2 hA) hN (by rw [natDegree_pow,ht]) (by omega)
  have he' : 2*(N-C b*A^2)*derivative A-A*derivative (N-C b*A^2) = F := by
    rw [derivative_sub,derivative_mul,derivative_C]
    linear_combination he+C b*scaled_derivative_pow A 2
  refine ⟨_,?_,?_,he'⟩
  · by_contra! hh
    exact hb.ne ((resonance ha hh he' hd).symm.trans ht)
  · simp [coeff_zero_eq_eval_zero] at hn ha₀ ⊢
    simp [hn,ha₀]

theorem variation (ha : 0 < A.natDegree) (hA : A.coeff 0 = 0) (hB : B.coeff 0 = 0)
    (hD : D.natDegree+1 < A.natDegree)
    (h₀ : D.coeff 0 = u*A.coeff 1) (hJ : J ≠ 0)
    (he : 2*A*derivative B-3*derivative A*B = C J*X)
    (hf : D*derivative B+2*A*derivative H-3*derivative D*B-2*derivative A*H = C (J*u)) :
    D = 0 := by
  let N := 2*A*H-3*B*D
  have hn : N.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero] at hA hB
    simp [N,coeff_zero_eq_eval_zero,hA,hB]
  have ht : 2*N*derivative A-A*derivative N = C J*(2:(Polynomial K))*X*D-C (J*u)*A := by
    dsimp only [N]
    simp only [derivative_sub,derivative_mul]
    norm_num [map_ofNat] at hf ⊢
    linear_combination 2*D*he-A*hf
  have hl : (C J*(2:Polynomial K)*X*D-C (J*u)*A).natDegree ≤ A.natDegree := by
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · apply le_trans natDegree_mul_le
      have ht := natDegree_mul_le (p := C J*(2:Polynomial K)) (q := X)
      have hu := natDegree_mul_le (p := C J) (q := 2)
      norm_num at ht hu
      omega
    · exact natDegree_C_mul_le _ _
  obtain ⟨Z,hZ,hz,hz'⟩ := trim ha hA hn ht hl
  let b := Z.coeff 1
  have hzb : Z = C b*X := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hZ,hz,map_zero,add_zero]
  rw [hzb,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,mul_one] at hz'
  have h₁ : A.coeff 1 ≠ 0 := by
    have hcoef := congrArg (fun p : Polynomial K => p.coeff 1) he
    rw [mul_assoc,mul_assoc (3:Polynomial K)] at hcoef
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_one_mul,
      Finset.sum_range_succ,coeff_derivative,hA,hB] at hcoef
    intro hh
    exact hJ (by simpa [hh] using hcoef.symm)
  have hb : b = J*u := by
    have hcoef := congrArg (fun p : Polynomial K => p.coeff 1) hz'
    rw [mul_assoc,mul_assoc (C b),mul_assoc (C J),mul_assoc (C J),mul_assoc (2:Polynomial K) X,map_mul,mul_assoc (C J) (C u)] at hcoef
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_mul_C,coeff_X_mul,
      coeff_mul_X,coeff_derivative,h₀] at hcoef
    apply mul_right_cancel₀ h₁
    linear_combination hcoef
  have hvar : D = C u*derivative A := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hJ)
      (by norm_num : (2:Polynomial K) ≠ 0)) X_ne_zero)
    rw [hb,map_mul] at hz'
    linear_combination -hz'
  by_cases hu : u = 0
  · rw [hvar,hu,map_zero,zero_mul]
  rw [hvar,natDegree_C_mul hu,natDegree_derivative] at hD
  omega

end J2.TwoRoots
