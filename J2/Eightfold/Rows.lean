module

public import J2.Eightfold.Scalar

/-! # Reading the critical coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {A B r : Polynomial K} {J : K}

def Thirds (A : Polynomial K) : Prop :=
  ∀ i, ¬(i ≤ 16 ∧ i%3 = 1) → A.coeff i = 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem monic_rows (ha : A.natDegree = 16) (hb : B.natDegree = 24)
    (ha' : Thirds A) (ha₀ : A.coeff 16 = 1) (hb₀ : B.coeff 24 = 1)
    (he : 2*A*derivative B-3*derivative A*B = C J) (hj : J ≠ 0)
    (hr : r.natDegree ≤ 14) (hd : A ∣ X^6*B-r) : False := by
  obtain ⟨L,hL⟩ := hd
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  have hl : L.natDegree ≤ 14 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le (X^6*B) r
    rw [hL,natDegree_mul hA h,ha,natDegree_X_pow_mul _ hB,hb] at hh
    omega
  have hL' (i : ℕ) (hi : 14 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hr' (i : ℕ) (hi : 14 < i) : r.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hb' (i : ℕ) (hi : 24 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  unfold Thirds at ha'
  have div (n : ℕ) := congrArg (fun p : Polynomial K => p.coeff n) hL
  simp only [coeff_sub,coeff_X_pow_mul'] at div
  simp only [coeff_product] at div
  have h0 := div 30
  have h1 := div 27
  have h2 := div 24
  have h3 := div 21
  have h4 := div 18
  have h5 := div 15
  norm_num [Finset.sum_range_succ] at h0 h1 h2 h3 h4 h5
  simp (disch := decide) only [ha',hL',hr',ha₀,hb₀,zero_mul,mul_zero,one_mul,
    add_zero,zero_add,sub_zero] at h0 h1 h2 h3 h4 h5
  rw [← h0] at h1 h2 h3 h4 h5
  rw [mul_assoc,mul_assoc (3:Polynomial K)] at he
  have clock (n : ℕ) := congrArg (fun p : Polynomial K => p.coeff n) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product] at clock
  have e0 := clock 0
  have e1 := clock 36
  have e2 := clock 33
  have e3 := clock 30
  have e4 := clock 27
  have e5 := clock 24
  have e6 := clock 21
  have e7 := clock 18
  have e8 := clock 15
  have e9 := clock 12
  have e10 := clock 9
  have e11 := clock 6
  norm_num [Finset.sum_range_succ,coeff_derivative] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  simp (disch := decide) only [ha',hb',ha₀,hb₀,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,
    zero_sub] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hn : A.coeff 1 ≠ 0 := fun hz => hj (by simpa [hz] using e0.symm)
  apply hn
  apply scalar (a := L.coeff 11) (b := L.coeff 8) (u := L.coeff 5) (v := L.coeff 2)
    (c1 := A.coeff 13) (c2 := A.coeff 10) (c3 := A.coeff 7) (c4 := A.coeff 4)
    (d1 := B.coeff 21) (d2 := B.coeff 18) (d3 := B.coeff 15) (d4 := B.coeff 12)
    (d5 := B.coeff 9) (d6 := B.coeff 6) (d7 := B.coeff 3) (d8 := B.coeff 0)
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination e4
  · linear_combination e5
  · linear_combination e6
  · linear_combination e7
  · linear_combination e8
  · linear_combination e9
  · linear_combination e10
  · linear_combination e11

end J2.Eightfold
