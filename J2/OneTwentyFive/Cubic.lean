module

public import J2.Poles.Leading
public import J2.HundredEight.FourTerminal

/-! # The cubic relation for a double pole in degree 125 -/

@[expose] public section
noncomputable section
namespace J2.OneTwentyFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {u v J : K} {A B R : Polynomial K}

theorem cubic {b e G l : K} (hu : u ≠ 0)
    (h₀ : b*G = -J) (h₅ : b*e = 3*u^3*G) (h₁₀ : 5*b*u^5 = 3*u^3*e)
    (hR : v*u^3 + b*l = e) (hL : u^3*l = u^5) : 15*v^3*u^2 = -8*J := by
  have hl : l = u^2 := mul_left_cancel₀ (pow_ne_zero 3 hu) (by rw [hL]; ring)
  subst l
  have he : 3*e = 5*b*u^2 := mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination -h₁₀)
  have hb : 3*v*u = 2*b :=
    mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination 3*hR + he)
  have hG : 5*b^2 = 9*u*G :=
    mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination 3*h₅ - b*he)
  apply mul_left_cancel₀ hu
  linear_combination (5/9)*(9*v^2*u^2 + 6*v*u*b + 4*b^2)*hb + (8/9)*b*hG + 8*u*h₀

set_option maxHeartbeats 1000000 in
theorem coefficient (hu : u ≠ 0) (ha : A.natDegree = 6) (hb : B.natDegree = 10)
    (hag : ∀ i ≤ 6, i ≠ 1 → i ≠ 6 → A.coeff i = 0)
    (hbg : ∀ i ≤ 10, i ≠ 0 → i ≠ 5 → i ≠ 10 → B.coeff i = 0)
    (hA : A.coeff 6 = u^3) (hB : B.coeff 10 = u^5)
    (he : 3*A*derivative B-5*derivative A*B = C (5*J))
    (hd : R.degree < 6) (hr : R.coeff 5 = v*A.coeff 6) (hv : A ∣ B-R) :
    15*v^3*u^2 = -8*J := by
  obtain ⟨L,hL⟩ := hv
  have hne : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hr' : R.natDegree ≤ 5 := by
    by_cases hz : R = 0
    · simp [hz]
    have hlt := (natDegree_lt_iff_degree_lt hz).mpr (show R.degree < ↑(6:ℕ) from hd)
    omega
  have hl : L.natDegree ≤ 4 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le B R
    rw [hL,natDegree_mul hne h,ha] at hh
    omega
  have hA' (i : ℕ) (hi : 6 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB' (i : ℕ) (hi : 10 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hL' (i : ℕ) (hi : 4 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' (i : ℕ) (hi : 5 < i) : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht := congrArg (fun p : Polynomial K => p.coeff 5) hL
  have hs := congrArg (fun p : Polynomial K => p.coeff 10) hL
  rw [mul_assoc,mul_assoc (5:Polynomial K)] at he
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have e₅ := congrArg (fun p : Polynomial K => p.coeff 5) he
  have e₁₀ := congrArg (fun p : Polynomial K => p.coeff 10) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₅ e₁₀ ht hs
  norm_num at e₀ e₅ e₁₀ ht hs
  simp (disch := decide) only [hA',hB',hL',hR',hag,hbg,hr,hA,hB,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero] at e₀ e₅ e₁₀ ht hs
  apply cubic (b := A.coeff 1) (G := B.coeff 0) (e := B.coeff 5) (l := L.coeff 4) hu
  · linear_combination (-1/5)*e₀
  · linear_combination (1/10)*e₅
  · linear_combination (1/5)*e₁₀
  · linear_combination -ht
  · linear_combination -hs

end J2.OneTwentyFive
