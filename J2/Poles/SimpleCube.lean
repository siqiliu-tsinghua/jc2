module

public import J2.NinetyNine.EightTerminal
public import J2.HundredEight.FourTerminal

/-! # The exchanged cubic numerator at a simple terminal point -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R Z : Polynomial K} {J v : K}

omit [CharZero K] in
private theorem quadratic (ha : A.natDegree = 2) (hz : Z.natDegree ≤ 2)
    (he : A*derivative Z-3*Z*derivative A = C J*B) :
    -4*A.coeff 2*Z.coeff 2 = J*B.coeff 3 := by
  have ha' (i : ℕ) (hi : 2 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hz' (i : ℕ) (hi : 2 < i) : Z.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hh := congrArg (fun p : Polynomial K => p.coeff 3) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_product,coeff_derivative,
    Finset.sum_range_succ] at hh
  norm_num [ha',hz'] at hh
  linear_combination hh

/-- Compute the residue of A³/B on a simple terminal block. The degree
drop of B² − c A³ identifies it with the reduced remainder up to scale. -/
theorem simple_cube (ha : A.natDegree = 2) (hb : B.natDegree = 3) (hj : J ≠ 0)
    (he : 2*A*derivative B-3*derivative A*B = C J)
    (hr : R.degree < 3) (hv : R.coeff 2 = v*B.coeff 3) (hd : B ∣ A^3-R) :
    4*v*B.coeff 3^2 = A.coeff 2^2*J := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  obtain ⟨c,hc⟩ := lower_natDegree (pow_ne_zero 3 hA) (pow_ne_zero 2 hB)
    (by rw [natDegree_pow,natDegree_pow,ha,hb]) (by rw [natDegree_pow,hb]; decide)
  let Z := B^2-C c*A^3
  have hz : Z.natDegree ≤ 2 := (NinetyNine.Eight.clock_degree (m := 1) ha hb hj
    (by rw [mul_right_comm 3]; exact he) (by rw [natDegree_pow,hb] at hc; exact hc)
    ⟨c,rfl⟩).2
  have ht : A*derivative Z-3*Z*derivative A = C J*B := by
    rw [show Z = _ from rfl,map_sub,derivative_mul,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    linear_combination B*he
  have hl : B.coeff 3^2 = c*A.coeff 2^3 := by
    have hh := coeff_eq_zero_of_natDegree_lt hc
    rw [coeff_sub,coeff_natDegree,coeff_C_mul,← show (A^3).natDegree = (B^2).natDegree by
      rw [natDegree_pow,natDegree_pow,ha,hb],coeff_natDegree,leadingCoeff_pow,
      leadingCoeff_pow,sub_eq_zero] at hh
    rw [← ha,← hb,coeff_natDegree,coeff_natDegree,ha,hb,hh]
  have hr' : R.natDegree ≤ 2 := by
    by_cases h : R = 0
    · simp [h]
    have : R.natDegree < 3 := (natDegree_lt_iff_degree_lt h).mpr hr
    omega
  have h₀ : Z+C c*R = 0 := by
    have hdiv : B ∣ Z+C c*R := by
      convert dvd_sub (dvd_pow_self B (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right hd (C c)) using 1
      unfold Z
      ring
    have hle := (natDegree_add_le Z (C c*R)).trans (max_le hz
      (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hr')))
    by_contra hn
    have := natDegree_le_of_dvd hdiv hn
    omega
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 2) h₀
  simp only [coeff_add,coeff_C_mul,hv,coeff_zero] at h₁
  have h₂ := quadratic ha hz ht
  have h₃ : B.coeff 3 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hB
  apply mul_right_cancel₀ h₃
  linear_combination A.coeff 2^2*h₂ + 4*A.coeff 2^3*h₁ + 4*v*B.coeff 3*hl

end J2.Poles
