module

public import J2.Integral364.Alone
public import J2.GD.Jet.Clock

/-! # The quartic constraint on the two squared centers -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

def quart (s p : K) : K[X] := X^4-C s*X^2+C p
def pair (a b : K) : K[X] := (X^2-C a)*(X^2-C b)

omit [CharZero K] in
theorem pair_eq (a b : K) : pair a b = quart (a+b) (a*b) := by
  simp only [quart,pair,map_mul,map_add]
  ring

omit [CharZero K] in
theorem first_clock (h : Clock 11 13 (X*F^3) (X*F*T) w) :
    (-2*F+20*X*derivative F)*T-13*(X*F)*derivative T = C w := by
  apply mul_left_cancel₀ h.nz
  have he := h.eqn
  norm_num [derivative_mul,derivative_pow,map_ofNat] at he
  linear_combination he

omit [CharZero K] in
theorem spread {s p : K} (h : Clock 11 13 (X*quart s p^3) (X*quart s p*T) w) :
    78*(X^4*T)-C (38*s)*(X^2*T)-C (2*p)*T -
    13*(X^5*derivative T-C s*(X^3*derivative T)+C p*(X^1*derivative T)) = C w := by
  have he := first_clock h
  norm_num [quart,derivative_mul,derivative_pow,map_ofNat] at he
  simp only [map_mul,map_ofNat]
  linear_combination he

theorem scalar {s p : K} (hu : 20*s+13*u = 0) (hv : -40*p+7*s*u+26*v = 0)
    (hw : -27*p*u-6*s*v+39*w = 0) (he : -14*p*v-19*s*w = 0) :
    338*p^2-156*p*s^2+19*s^4 = 0 := by
  linear_combination -2197/140*he - 2197/140*(19*s/39)*hw -
    13*(91*p+19*s^2)/140*hv - s*(1586*p-133*s^2)/140*hu

theorem quartic {s p : K} (h : Clock 11 13 (X*quart s p^3) (X*quart s p*T) w)
    (hm : T.Monic) (hd : T.natDegree = 6) :
    338*p^2-156*p*s^2+19*s^4 = 0 := by
  have hh := spread h
  have ht : T.coeff 6 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hz (n) (hn : 6 < n) : T.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  have h₁ := congrArg (fun p => coeff p 8) hh
  have h₂ := congrArg (fun p => coeff p 6) hh
  have h₃ := congrArg (fun p => coeff p 4) hh
  have h₄ := congrArg (fun p => coeff p 2) hh
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,
    coeff_C] at h₁ h₂ h₃ h₄
  norm_num [ht,hz 8 (by decide)] at h₁ h₂ h₃ h₄
  exact scalar (u := T.coeff 4) (v := T.coeff 2) (w := T.coeff 0)
    (by linear_combination h₁/2) (by linear_combination h₂/2)
    (by linear_combination h₃/2) (by linear_combination h₄/2)

end J2.Integral364
