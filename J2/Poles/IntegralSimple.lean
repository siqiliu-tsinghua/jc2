module

public import J2.Poles.SimpleSquare

/-! # The simple quadratic-cubic amplitude at an integral angle -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A B T R : K[X]} {J z u v : K}

private theorem const_derivative (h : A.natDegree ≤ 1) : derivative A = C (A.coeff 1) := by
  have hh := eq_C_of_natDegree_eq_zero (p := derivative A)
    (by rw [natDegree_derivative]; omega)
  simpa [coeff_derivative] using hh

private theorem integral_flux (ha : A.natDegree = 2) (ht : T.natDegree = 1) (hr : R.natDegree ≤ 1)
    (he : 2*A*derivative (A*T+R)-3*derivative A*(A*T+R) = C J) :
    12*(R.coeff 1)^2 = J*T.coeff 1 := by
  let t := C (T.coeff 1)
  let l := C (R.coeff 1)
  let W := 2*A*t-derivative A*T+2*l
  have ht' : derivative T = t := const_derivative ht.le
  have hr' : derivative R = l := const_derivative hr
  rw [derivative_add,derivative_mul,ht',hr'] at he
  have hw : A*W = C J+3*(derivative A*R) := by
    unfold W
    linear_combination he
  have hd : (derivative A).natDegree = 1 := by rw [natDegree_derivative,ha]
  have hw' : W.natDegree = 0 := by
    by_cases hn : W = 0
    · simp [hn]
    have hl : (A*W).natDegree ≤ 2 := by
      rw [hw]
      apply natDegree_add_le .. |>.trans
      refine max_le (by rw [natDegree_C]; decide) ?_
      rw [← map_ofNat C (n := 3)]
      exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)) hn,ha] at hl
    omega
  have dw : derivative W = 0 := by rw [eq_C_of_natDegree_eq_zero hw',derivative_C]
  have da : derivative (derivative (derivative A)) = 0 := by
    rw [const_derivative hd.le,derivative_C]
  have e₁ := congrArg derivative hw
  norm_num [derivative_mul,dw,hr',map_ofNat] at e₁
  have e₂ := congrArg derivative e₁
  norm_num [derivative_mul,dw,hr',da,map_ofNat,l] at e₂
  have hW : W = 6*l := by
    apply mul_left_cancel₀ (derivative_ne_zero.mpr (by omega : (derivative A).natDegree ≠ 0))
    unfold l
    linear_combination e₂
  have h₁ : 2*A*t-derivative A*T = 4*l := by
    dsimp [W] at hW
    linear_combination hW
  have h₂ := congrArg derivative h₁
  norm_num [derivative_mul,t,l,ht',map_ofNat] at h₂
  rw [hW] at e₁ hw
  apply C_injective
  rw [map_mul,map_pow,map_ofNat,map_mul]
  change 12*l^2 = C J*t
  have h₃ : 3*derivative A*t*R = 3*derivative A*T*l := by
    unfold t at *
    linear_combination 3*R*h₂-T*e₁
  linear_combination t*hw-3*l*h₁+h₃

/-- No parity hypothesis is needed for the square of the first residue
of a quadratic-cubic pair, even at an integral terminal slope. -/
theorem EndForm.simple_integral (h : EndForm 2 3 1 1 A B u J)
    (hd : R.degree < 2) (hr : R.coeff 1 = v*A.coeff 2) (hv : A ∣ B-R) :
    12*v^2*u^3 = J := by
  have ha : A.natDegree = 2 := h.da
  have hb : B.natDegree = 3 := h.db
  have hh : R.natDegree ≤ 1 := by
    by_cases hn : R = 0
    · simp [hn]
    have h' : R.natDegree < 2 := (natDegree_lt_iff_degree_lt hn).mpr hd
    omega
  obtain ⟨T,hT⟩ := hv
  have ht : T.natDegree = 1 := by
    have hd := natDegree_sub_eq_left_of_natDegree_lt (p := B) (q := R) (by omega)
    rw [hT,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)) (by
      intro e; rw [e,mul_zero] at hT; rw [e,mul_zero,natDegree_zero] at hd; omega)] at hd
    omega
  have hx : A.coeff 2*T.coeff 1 = B.coeff 3 := by
    have he := congrArg (fun p : K[X] => p.coeff 3) hT
    have htop := coeff_mul_degree_add_degree A T
    rw [← coeff_natDegree,← coeff_natDegree,ha,ht] at htop
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 3),sub_zero] at he
    exact htop.symm.trans he.symm
  have he : 2*A*derivative B-3*derivative A*B = C J := by simpa using h.eqn
  rw [sub_eq_iff_eq_add.mp hT] at he
  have h₁ := integral_flux ha ht hh he
  have h₂ : A.coeff 2 = u^2 := h.leadA
  have h₃ : B.coeff 3 = u^3 := h.leadB
  have hn : u ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),← ha,coeff_natDegree,leadingCoeff_eq_zero] at h₂
    rw [h₂,natDegree_zero] at ha
    contradiction
  rw [h₂,h₃] at hx
  have hv : T.coeff 1 = u := mul_left_cancel₀ (pow_ne_zero 2 hn) (by linear_combination hx)
  rw [hr,h₂,hv] at h₁
  apply mul_left_cancel₀ hn
  linear_combination h₁

end J2
