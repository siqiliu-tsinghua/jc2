module

public import J2.Univariate.Clock

/-! # The obstruction to cancellation for two fourfold orbits -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {S f : K[X]} {a b : K}

/- If the sum were zero the two free coefficients of the degree-nine
polynomial would be related. The indicated linear combination of its
clock rows cancels every coefficient of S up to degree 33. -/
set_option maxHeartbeats 1200000 in
theorem clock_gap (h : Clock 11 3 f S 1) (hd : f.natDegree = 9)
    (hf : f = X^9+C a*X^5+C b*X) (hb : b ≠ 0) : 5*a^2 ≠ 18*b := by
  intro hm
  have ha : a ≠ 0 := by rintro rfl; simp [hb] at hm
  have hs : S.natDegree ≤ 33 := by
    by_cases h₁ : 1 < S.natDegree
    · have := h.degree (by omega) h₁
      omega
    omega
  have h₃₇ := coeff_eq_zero_of_natDegree_lt (show S.natDegree < 37 by omega)
  have hh := h.eqn
  rw [hf] at hh
  norm_num [derivative_add,derivative_mul,derivative_pow] at hh
  rw [map_ofNat,map_ofNat] at hh
  have ht : 11*(9*(S*X^8)+C a*(5*(S*X^4))+C b*S) -
      3*(derivative S*X^9+C a*(derivative S*X^5)+C b*(derivative S*X^1)) =
      X^9+C a*X^5+C b*X := by linear_combination hh
  have row (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) ht
  have e0 := row 1
  have e1 := row 5
  have e2 := row 9
  have e3 := row 13
  have e4 := row 17
  have e5 := row 21
  have e6 := row 25
  have e7 := row 29
  have e8 := row 33
  have e9 := row 37
  have he : b = 5*a^2/18 := by linear_combination -hm/18
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X,
    coeff_mul_X_pow',coeff_X_pow,coeff_derivative,h₃₇,he]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  apply pow_ne_zero 2 ha
  linear_combination - 8262/275*e0
    + 798/55*a^1*e1
    - 394/55*a^2*e2
    + 227/63*a^3*e3
    - 365/198*a^4*e4
    + 5125/5346*a^5*e5
    - 8125/16038*a^6*e6
    + 235625/866052*a^7*e7
    - 771875/5196312*a^8*e8
    + 3859375/46766808*a^9*e9

end J2.Simple34
