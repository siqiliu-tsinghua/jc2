module

public import J2.TwelveOrbit.Square

/-! # The squared residue for a simple terminal of degrees four and five -/

@[expose] public section
noncomputable section
namespace J2.EighthRoot360
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {v J : K}

theorem square_value {a b d e l : K} (he : e ≠ 0)
    (h₁ : a*d = J) (h₂ : 5*a*e = 4*b*d) (h₃ : 2*a*b-v*e = d*l)
    (h₄ : b^2 = e*l) :
    20*v^2*e^3 = 9*b^3*J := by
  have hr : 4*v*e = 3*a*b := by
    apply mul_left_cancel₀ he
    linear_combination -4*e*h₃ + b*h₂ + 4*d*h₄
  have ht : 5*a^2*e = 4*b*J := by linear_combination a*h₂+4*b*h₁
  linear_combination (5/4)*e*(4*v*e+3*a*b)*hr + (9/4)*b^2*ht

set_option maxHeartbeats 600000 in
theorem leading_square (ha : A.natDegree = 4) (hb : B.natDegree = 5)
    (hag : ∀ i, i ≠ 0 → i ≠ 4 → A.coeff i = 0)
    (hbg : ∀ i, i ≠ 1 → i ≠ 5 → B.coeff i = 0)
    (he : 4*A*derivative B-5*derivative A*B = C (4*J))
    (hd : R.degree < 5) (hr : R.coeff 4 = v*B.coeff 5) (hv : B ∣ A^2-R) :
    20*v^2*B.coeff 5^3 = 9*A.coeff 4^3*J := by
  obtain ⟨L,hL⟩ := hv
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  have hn : B.coeff 5 ≠ 0 := by rw [← hb,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hB
  have hr' : R.natDegree ≤ 4 := by
    by_cases hz : R = 0
    · simp [hz]
    have hlt := (natDegree_lt_iff_degree_lt hz).mpr (show R.degree < ↑(5:ℕ) from hd)
    omega
  have hl : L.natDegree ≤ 3 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le (A^2) R
    rw [hL,natDegree_mul hB h,hb,natDegree_pow,ha] at hh
    omega
  have hL' (i : ℕ) (hi : 3 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' (i : ℕ) (hi : 4 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [pow_two] at hL
  have ht := congrArg (fun p : Polynomial K => p.coeff 4) hL
  have hs := congrArg (fun p : Polynomial K => p.coeff 8) hL
  rw [mul_assoc,mul_assoc (5:Polynomial K)] at he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have e₄ := congrArg (fun p : Polynomial K => p.coeff 4) he
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₄ ht hs
  simp (disch := decide) only [hL',hR',hag,hbg,hr,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    at e₀ e₄ ht hs
  apply square_value (a := A.coeff 0) (d := B.coeff 1) (l := L.coeff 3) hn
  · linear_combination (1/4)*e₀
  · linear_combination (1/4)*e₄
  · linear_combination ht
  · linear_combination hs

end J2.EighthRoot360
