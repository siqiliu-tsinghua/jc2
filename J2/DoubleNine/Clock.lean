module

public import J2.Univariate.Change

/-! # The symmetric obstruction imposed by the clock -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f S : K[X]} {a b u v : K}

/- The ten clock rows at powers congruent to one modulo four. -/
set_option maxHeartbeats 1800000 in
theorem relation (h : Clock 11 3 f S 1) (hd : f.natDegree = 9)
    (hf : f = X^9+C a*X^5+C b*X) :
    77*b*(a^2-4*b)*(a*(5*a^6-63*a^4*b+270*a^2*b^2-405*b^3)) = 0 := by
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
  norm_num [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X,
    coeff_mul_X_pow',coeff_X_pow,coeff_derivative,h₃₇]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  linear_combination
    (-455*a^9 + 7560*a^7*b - 47628*a^5*b^2 + 136080*a^3*b^3 - 153090*a*b^4)*e0 +
    (70*a^8*b - 1176*a^6*b^2 + 7560*a^4*b^3 - 22680*a^2*b^4 + 34020*b^5)*e1 +
    (7*a^7*b^2 - 126*a^5*b^3 + 945*a^3*b^4 - 5670*a*b^5)*e2 +
    (4*a^6*b^3 - 90*a^4*b^4 + 1620*a^2*b^5 + 1620*b^6)*e3 +
    (7*a^5*b^4 - 420*a^3*b^5 - 1890*a*b^6)*e4 +
    (70*a^4*b^5 + 1260*a^2*b^6 + 756*b^7)*e5 +
    (-455*a^3*b^6 - 1638*a*b^7)*e6 +
    (1456*a^2*b^7 + 1092*b^8)*e7 -
    3458*a*b^8*e8 + 6916*b^9*e9

def obstruction (t b : K) := t*(5*t^3-63*t^2*b+270*t*b^2-405*b^3)

theorem obstruction_zero (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (h : Clock 11 3 (X*expand K 4 ((X-C u)*(X-C v))) S 1) :
    obstruction ((u+v)^2) (u*v) = 0 := by
  have hd : (X*expand K 4 ((X-C u)*(X-C v))).natDegree = 9 := by
    rw [natDegree_mul X_ne_zero ((expand_ne_zero (by decide : 0 < 4)).mpr
      (mul_ne_zero (X_sub_C_ne_zero u) (X_sub_C_ne_zero v))),natDegree_expand,
      (monic_X_sub_C u).natDegree_mul (monic_X_sub_C v)]
    simp
  have ht := relation h hd (a := -(u+v)) (b := u*v)
    (by rw [map_mul,map_sub,map_sub,expand_X,expand_C,expand_C,map_neg,map_add,map_mul]; ring)
  have hd' : (-(u+v))^2-4*u*v ≠ 0 := by
    rw [show (-(u+v))^2-4*u*v = (u-v)^2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.mpr huv)
  rw [← mul_assoc (4:K) u] at ht
  have he := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (mul_ne_zero hu hv)) hd')
  unfold obstruction
  linear_combination -(u+v)*he

end J2.DoubleNine
