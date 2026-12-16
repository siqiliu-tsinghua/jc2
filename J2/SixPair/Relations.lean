module

public import J2.SixPair.Operator

/-! # Two equations for the light quadratic obtained from the mother clock -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial

variable {K : Type*} [Field K] {u v : K} {T : K[X]}

def constraint (u v : K) :=
  18769*u^4-83356*u^3*v-8698*u^3+142394*u^2*v^2-53655*u^2*v+8792*u^2-110446*u*v^3+155379*u*v^2
  -53655*u*v-8698*u+33614*v^4-110446*v^3+142394*v^2-83356*v+18769

def fifth {R : Type*} [CommRing R] (u v : R) :=
  -195*u^5-36859*u^4+135807*u^3*v+8120*u^3-159152*u^2*v^2+73892*u^2*v+8120*u^2+69629*u*v^3
  -159152*u*v^2+135807*u*v-36859*u-195

set_option maxHeartbeats 3500000 in
theorem relations [CharZero K] (he : operator u v T = C 29) (hd : T.natDegree = 8) :
    constraint u v = 0 ∧ fifth u v = 0 := by
  have row (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) he
  have hz := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 9 by omega)
  have h₀ : 8580*T.coeff 0 = -8580 := by
    have hr := row 0
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr)/(-29)
  have h₁ : 8580*T.coeff 1 = 10920*u-10920*v-33540 := by
    have hr := row 1
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(-28*u+28*v+86)*h₀)/(-22)
  have h₂ : 8580*T.coeff 2 = -15288*u^2+30576*u*v+66768*u-15288*v^2-51324*v-128388 := by
    have hr := row 2
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(57*u-84*v-57)*h₀-(-21*u+21*v+72)*h₁)/(-15)
  have h₃ : 8580*T.coeff 3 = 26754*u^3-80262*u^2*v-159432*u^2+80262*u*v^2+264537*u*v+430872*u
    -26754*v^3-105105*v^2-295113*v-721188 := by
    have hr := row 3
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(56*v)*h₀-(50*u-70*v-50)*h₁-(-14*u+14*v+58)*h₂)/(-8)
  have h₄ : 8580*T.coeff 4 = -187278*u^4+749112*u^3*v+1635816*u^3-1123668*u^2*v^2-4328415*u^2*v
    -6502704*u^2+749112*u*v^3+3749382*u*v^2+9995895*u*v+15614976*u
    -187278*v^4-1056783*v^3-3693963*v^2-10280088*v-26211588 := by
    have hr := row 4
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(49*v)*h₁-(43*u-56*v-43)*h₂-(-7*u+7*v+44)*h₃)/(-1)
  have h₅ : 8580*T.coeff 5 = 775866*u^4-3076710*u^3*v-7061964*u^3+4574934*u^2*v^2+18564273*u^2*v
    +28971696*u^2-3023202*u*v^3-15996981*u*v^2-44072847*u*v-71162520*u
    +749112*v^4+4494672*v^3+16132662*v^2+45480162*v+126730812 := by
    have hr := row 5
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(42*v)*h₂-(36*u-42*v-36)*h₃-(30)*h₄)/(6)
  have h₆ : 8580*T.coeff 6 = -1219218*u^4+4766034*u^3*v+11246664*u^3-6998082*u^2*v^2
    -29047473*u^2*v-46678632*u^2+4574934*u*v^3+24692031*u*v^2
    +69139161*u*v+112650384*u-1123668*v^4-6875778*v^3-24953838*v^2
    -65182488*v-214448388 := by
    have hr := row 6
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(35*v)*h₃-(29*u-28*v-29)*h₄-(7*u-7*v+16)*h₅)/(13)
  have h₇ : 8580*T.coeff 7 = 870870*u^4-3309306*u^3*v-8086650*u^3+4766034*u^2*v^2+20117097*u^2*v
    +35960232*u^2-3076710*u*v^3-16791957*u*v^2-52613946*u*v-78833832*u
    +749112*v^4+4628442*v^3+20841807*v^2+31840347*v+160848732 := by
    have hr := row 7
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(28*v)*h₄-(22*u-14*v-22)*h₅-(14*u-14*v+2)*h₆)/(20)
  have h₈ : 8580*T.coeff 8 = -248820*u^4+870870*u^3*v+617584*u^3-1219218*u^2*v^2+750288*u^2*v
    -11218592*u^2+775866*u*v^3-2735425*u*v^2+20507872*u*v+21579712*u
    -187278*v^4+1899877*v^3-15208963*v^2+4474932*v-47649668 := by
    have hr := row 8
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C] at hr
    linear_combination (8580*hr-(21*v)*h₅-(15*u-15)*h₆-(21*u-21*v-12)*h₇)/(27)
  constructor
  · unfold constraint
    have hr := row 9
    norm_num [operator,sub_mul,coeff_X_pow_mul',coeff_C_mul,coeff_eulerOp,coeff_C,hz] at hr
    linear_combination (8580*hr-(14*v)*h₆-(8*u+14*v-8)*h₇-(28*u-28*v-26)*h₈)/(-2552)
  unfold fifth
  have ht := endpoint he
  rw [eval_eight hd] at ht
  linear_combination (8580*ht-u*(h₀+h₁+h₂+h₃+h₄+h₅+h₆+h₇+h₈))/44

end J2.SixPair
