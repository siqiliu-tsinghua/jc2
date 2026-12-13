module

public import J2.Poles.Leading
public import J2.OneFifty.Cube

/-! # The double-root contribution for the ratio two to three -/

@[expose] public section
noncomputable section
namespace J2.Poles.Square
open Polynomial

variable {K : Type*} [Field K] {u v L : K} {A B R T : Polynomial K} {m n : ℕ}

theorem quotient_bound (ha : A.natDegree = m) (hm : 0 < m)
    (hb : B.natDegree = m+n) (hr : R.degree < m) (ht : B-R = A*T) :
    T.natDegree ≤ n := by
  by_cases hz : T = 0
  · simp [hz]
  have hne : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; omega
  have hr' : R.natDegree < m := by
    by_cases h₀ : R = 0
    · simpa [h₀]
    exact (natDegree_lt_iff_degree_lt h₀).mpr hr
  have hh := natDegree_sub_le B R
  rw [ht,natDegree_mul hne hz] at hh
  omega

variable [CharZero K]

theorem scalar {b e G l : K} (hu : u ≠ 0)
    (h₀ : -3*b*G = L) (h₃ : b*e = 4*u^2*G) (h₆ : 3*b*u^3 = 2*u^2*e)
    (hR : e-v*u^2 = b*l) (hL : u^3 = u^2*l) : 9*v^3*u^2 = -L := by
  have hl : l = u := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination -hL)
  subst l
  have he : 3*b*u = 2*e := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h₆)
  have hb : b = 2*v*u := mul_left_cancel₀ hu (by linear_combination he + 2*hR)
  subst b
  have hf : e = 3*v*u^2 := by linear_combination -1/2*he
  subst e
  have hg : G = 3*v^2*u/2 := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination -1/4*h₃)
  rw [← h₀,hg]
  ring

set_option maxHeartbeats 600000 in
theorem double (hu : u ≠ 0) (ha : A.natDegree = 4) (hb : B.natDegree = 6)
    (hag : ∀ i ≤ 4, i ≠ 1 → i ≠ 4 → A.coeff i = 0)
    (hbg : ∀ i ≤ 6, i ≠ 0 → i ≠ 3 → i ≠ 6 → B.coeff i = 0)
    (hA : A.coeff 4 = u^2) (hB : B.coeff 6 = u^3)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 4) (hr : R.coeff 3 = v*A.coeff 4) (hv : A ∣ B-R) :
    9*v^3*u^2 = -L := by
  obtain ⟨T,hT⟩ := hv
  have hl := quotient_bound ha (by decide) (n := 2) hb hd hT
  have hA' (i : ℕ) (hi : 4 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB' (i : ℕ) (hi : 6 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hT' (i : ℕ) (hi : 2 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' := (degree_lt_iff_coeff_zero R 4).mp hd
  have h₃ := congrArg (fun p : Polynomial K => p.coeff 3) hT
  have h₆ := congrArg (fun p : Polynomial K => p.coeff 6) hT
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  have e₃ := congrArg (fun p : Polynomial K => p.coeff 3) he
  have e₆ := congrArg (fun p : Polynomial K => p.coeff 6) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₃ e₆ h₃ h₆
  norm_num at e₀ e₃ e₆ h₃ h₆
  simp (disch := decide) only [hA',hB',hT',hR',hag,hbg,hr,hA,hB,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero] at e₀ e₃ e₆ h₃ h₆
  apply scalar (b := A.coeff 1) (G := B.coeff 0) (e := B.coeff 3) (l := T.coeff 2) hu
  · linear_combination e₀
  · linear_combination (1/3)*e₃
  · linear_combination (1/3)*e₆
  · linear_combination h₃
  · linear_combination h₆

end J2.Poles.Square
