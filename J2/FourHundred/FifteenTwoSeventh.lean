module

public import J2.FourHundred.FifteenTwoLeading

/-! # The removable fourth row and the two highest terms of the seventh -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

variable [CharZero K]

set_option maxHeartbeats 1800000 in
theorem solve4 (hb : b ≠ 0)
    (h : lin 4 (sm b) (lg b) (term 3 a) (term 12 e+term 7 d+term 2 c) = 0) :
    a = 0 ∧ c = b^2*e ∧ d = 2*b*e := by
  have h0 := congrArg (fun A : K[X] => A.coeff 12) h
  have h1 := congrArg (fun A : K[X] => A.coeff 7) h
  have h2 := congrArg (fun A : K[X] => A.coeff 2) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2
  have ha : a = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination -4*h2/75
  subst a
  have hd : d = 2*b*e := by linear_combination -h0/40
  subst d
  exact ⟨rfl, by linear_combination -h1/80, rfl⟩

set_option maxHeartbeats 1800000 in
theorem solve7 (hb : b ≠ 0)
    (h : lin 7 (sm b) (lg b) (term 7 k+term 2 a) (term 16 f+term 11 e+term 6 d+term 1 c) = 0) :
    a = k*b/22 ∧ f = 5*k/2 ∧ e = 85*k*b/22 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 21) h
  have h1 := congrArg (fun A : K[X] => A.coeff 16) h
  have h2 := congrArg (fun A : K[X] => A.coeff 11) h
  have h3 := congrArg (fun A : K[X] => A.coeff 6) h
  have h4 := congrArg (fun A : K[X] => A.coeff 1) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2 h3 h4
  have ha : a = k*b/22 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination 23*b^4/275*h0 - 2*b^3/55*h1 + 4*b^2/825*h2 +
      8*b/1925*h3 - 16/275*h4
  have hf : f = 5*k/2 := by linear_combination h0/50
  subst a f
  exact ⟨rfl,rfl,by linear_combination h1/10⟩

end J2.FourHundred.FifteenTwo.Jet
