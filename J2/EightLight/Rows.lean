module

public import J2.Eightfold.Radial

/-! # The two-point clock with eight light roots -/

@[expose] public section
noncomputable section
namespace J2.EightLight
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [CommRing K]

/-- The top coefficient of M is z and that of G is -u. Each interior coefficient
has weight equal to the distance from its nearest endpoint. The product of
the two middle coefficients has zero multiplier, so row seven has weight five. -/
structure Rows (q a b c d e f g z h i j k l u : K) : Prop where
  eq1 : 10*h+12*a = -182*q
  eq2 : 7*i+9*a*h+11*b = 1183*q^2
  eq3 : 4*j+6*a*i+8*b*h+10*c = -4732*q^3
  eq4 : k*q^2+3*a*j+5*b*i+7*c*h+9*d = 13013*q^4
  eq5 : -2*l*q^4+2*b*j+4*c*i+6*d*h+8*e*q^2 = -26026*q^5
  eq6 : 5*u*q^6-3*a*l*q^4-b*k*q^2+c*j+3*d*i+5*e*h*q^2+7*f*q^4 = 39039*q^6
  eq7 : 6*a*u*q^4-4*b*l*q^2-2*c*k+2*e*i+4*f*h*q^2+6*g*q^4 = -44616*q^5
  eq8 : 7*b*u*q^4-5*c*l*q^2-3*d*k-e*j+f*i*q^2+3*g*h*q^4+5*z*q^6 = 39039*q^6
  eq9 : 8*c*u*q^2-6*d*l-4*e*k-2*f*j+2*z*h*q^4 = -26026*q^5
  eq10 : 9*d*u-7*e*l-5*f*k-3*g*j-z*i*q^2 = 13013*q^4
  eq11 : 10*e*u-8*f*l-6*g*k-4*z*j = -4732*q^3
  eq12 : 11*f*u-9*g*l-7*z*k = 1183*q^2
  eq13 : 12*g*u-10*z*l = -182*q
  last : z*u = 1

variable {q a b c d e f g z h i j k l u : K}

theorem Rows.scale (v : Rows q a b c d e f g z h i j k l u) (t : K) :
    Rows (q*t) (a*t) (b*t^2) (c*t^3) (d*t^4) (e*t^3) (f*t^2) (g*t) z (h*t) (i*t^2) (j*t^3) (k*t^2) (l*t) u := by
  constructor
  · linear_combination t*v.eq1
  · linear_combination t^2*v.eq2
  · linear_combination t^3*v.eq3
  · linear_combination t^4*v.eq4
  · linear_combination t^5*v.eq5
  · linear_combination t^6*v.eq6
  · linear_combination t^5*v.eq7
  · linear_combination t^6*v.eq8
  · linear_combination t^5*v.eq9
  · linear_combination t^4*v.eq10
  · linear_combination t^3*v.eq11
  · linear_combination t^2*v.eq12
  · linear_combination t*v.eq13
  exact v.last

theorem Rows.map {L : Type*} [CommRing L] (v : Rows q a b c d e f g z h i j k l u) (φ : K →+* L) :
    Rows (φ q) (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ z) (φ h) (φ i) (φ j) (φ k) (φ l) (φ u) := by
  constructor
  · simpa [map_ofNat] using congrArg φ v.eq1
  · simpa [map_ofNat] using congrArg φ v.eq2
  · simpa [map_ofNat] using congrArg φ v.eq3
  · simpa [map_ofNat] using congrArg φ v.eq4
  · simpa [map_ofNat] using congrArg φ v.eq5
  · simpa [map_ofNat] using congrArg φ v.eq6
  · simpa [map_ofNat] using congrArg φ v.eq7
  · simpa [map_ofNat] using congrArg φ v.eq8
  · simpa [map_ofNat] using congrArg φ v.eq9
  · simpa [map_ofNat] using congrArg φ v.eq10
  · simpa [map_ofNat] using congrArg φ v.eq11
  · simpa [map_ofNat] using congrArg φ v.eq12
  · simpa [map_ofNat] using congrArg φ v.eq13
  simpa using congrArg φ v.last

set_option maxHeartbeats 2100000 in
theorem read {F : Type*} [Field F] [CharZero F] {M G : Polynomial F} (v : Mother.Chart 8 6 M G) :
    Rows 1 (M.coeff 1) (M.coeff 2) (M.coeff 3) (M.coeff 4) (M.coeff 5) (M.coeff 6) (M.coeff 7) (M.coeff 8)
      (G.coeff 1) (G.coeff 2) (G.coeff 3) (G.coeff 4) (G.coeff 5) (-G.coeff 6) := by
  have hm (n : ℕ) (hn : 8 < n) := v.light_zero n hn
  have hg (n : ℕ) (hn : 6 < n) := v.aux_zero n hn
  constructor
  · have he := v.row 1
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 2
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 3
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 4
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 5
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 6
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    linear_combination he
  · have he := v.row 7
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hg,mul_zero] at he
    linear_combination he
  · have he := v.row 8
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hg,mul_zero] at he
    linear_combination he
  · have he := v.row 9
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 10
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 11
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 12
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 13
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero] at he
    linear_combination he
  · have he := v.row 14
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero] at he
    linear_combination (1/13)*he

end J2.EightLight
