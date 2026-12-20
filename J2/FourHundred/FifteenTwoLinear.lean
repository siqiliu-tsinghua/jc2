module

public import J2.FourHundred.FifteenTwoLeading

/-! # The first two rows of the linearized bracket -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

variable [CharZero K]

set_option maxHeartbeats 1800000 in
theorem solve1 (hb : b ≠ 0)
    (h : lin 1 (sm b) (lg b) (term 4 a) (term 13 e+term 8 d+term 3 c) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 18) h
  have h1 := congrArg (fun A : K[X] => A.coeff 13) h
  have h2 := congrArg (fun A : K[X] => A.coeff 8) h
  have h3 := congrArg (fun A : K[X] => A.coeff 3) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2 h3
  have ha : a = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination -34*b^3/1625*h0 - 4*b^2/1625*h1 - 8*b/2925*h2 - 16/325*h3
  subst a
  have he : e = 0 := by linear_combination -h0/10
  subst e
  have hd : d = 0 := by linear_combination -h1/50
  subst d
  have hc : c = 0 := by linear_combination -h2/90
  exact ⟨rfl,hc,rfl,rfl⟩

set_option maxHeartbeats 1800000 in
theorem solve2 (hb : b ≠ 0)
    (h : lin 2 (sm b) (lg b) (term 2 a) (term 11 e+term 6 d+term 1 c) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 16) h
  have h1 := congrArg (fun A : K[X] => A.coeff 11) h
  have h2 := congrArg (fun A : K[X] => A.coeff 6) h
  have h3 := congrArg (fun A : K[X] => A.coeff 1) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2 h3
  have ha : a = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination b^3/125*h0 + 2*b^2/875*h1 + 4*b/875*h2 - 8/175*h3
  subst a
  have he : e = 0 := by linear_combination -h0/20
  subst e
  have hd : d = 0 := by linear_combination -h1/60
  subst d
  have hc : c = 0 := by linear_combination -h2/100
  exact ⟨rfl,hc,rfl,rfl⟩

end J2.FourHundred.FifteenTwo.Jet
