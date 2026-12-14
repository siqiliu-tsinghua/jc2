module

public import J2.Eightfold.Radial

/-! # The twelve clock rows graded from the nearer endpoint -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Polynomial

variable {K : Type*} [CommRing K]

/-- The coefficients at distance r from the nearest endpoint carry weight r.
The constant terms are 1, and the highest coefficients are z and -u. -/
structure Rows (q a b c d z e f g h i j u : K) : Prop where
  eq1 : 10*e+12*a = -156*q
  eq2 : 7*f+9*a*e+11*b = 858*q^2
  eq3 : 4*g+6*a*f+8*b*e+10*c*q = -2860*q^3
  eq4 : h*q+3*a*g+5*b*f+7*c*e*q+9*d*q^3 = 6435*q^4
  eq5 : -2*i*q^3+2*b*g+4*c*f*q+6*d*e*q^3+8*z*q^5 = -10296*q^5
  eq6 : -5*j*q^4-3*a*i*q^2-b*h+c*g+3*d*f*q^2+5*z*e*q^4 = 12012*q^5
  eq7 : 8*u*q^5-6*a*j*q^3-4*b*i*q-2*c*h+2*z*f*q^3 = -10296*q^5
  eq8 : 9*a*u*q^3-7*b*j*q-5*c*i-3*d*h-z*g*q = 6435*q^4
  eq9 : 10*b*u*q-8*c*j-6*d*i-4*z*h = -2860*q^3
  eq10 : 11*c*u-9*d*j-7*z*i = 858*q^2
  eq11 : 12*d*u-10*z*j = -156*q
  last : z*u = 1

variable {q a b c d z e f g h i j u : K}

theorem Rows.scale (v : Rows q a b c d z e f g h i j u) (t : K) :
    Rows (q*t) (a*t) (b*t^2) (c*t^2) (d*t) z (e*t) (f*t^2) (g*t^3) (h*t^3) (i*t^2) (j*t) u := by
  constructor
  · linear_combination t^1*v.eq1
  · linear_combination t^2*v.eq2
  · linear_combination t^3*v.eq3
  · linear_combination t^4*v.eq4
  · linear_combination t^5*v.eq5
  · linear_combination t^5*v.eq6
  · linear_combination t^5*v.eq7
  · linear_combination t^4*v.eq8
  · linear_combination t^3*v.eq9
  · linear_combination t^2*v.eq10
  · linear_combination t^1*v.eq11
  exact v.last

theorem Rows.map {L : Type*} [CommRing L] (v : Rows q a b c d z e f g h i j u) (φ : K →+* L) :
    Rows (φ q) (φ a) (φ b) (φ c) (φ d) (φ z) (φ e) (φ f) (φ g) (φ h) (φ i) (φ j) (φ u) := by
  rcases v with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  constructor
  · simpa [map_ofNat] using congrArg φ h1
  · simpa [map_ofNat] using congrArg φ h2
  · simpa [map_ofNat] using congrArg φ h3
  · simpa [map_ofNat] using congrArg φ h4
  · simpa [map_ofNat] using congrArg φ h5
  · simpa [map_ofNat] using congrArg φ h6
  · simpa [map_ofNat] using congrArg φ h7
  · simpa [map_ofNat] using congrArg φ h8
  · simpa [map_ofNat] using congrArg φ h9
  · simpa [map_ofNat] using congrArg φ h10
  · simpa [map_ofNat] using congrArg φ h11
  · simpa using congrArg φ h12

set_option maxHeartbeats 1500000 in
theorem read {F : Type*} [Field F] [CharZero F] {M G : Polynomial F} (v : Chart 5 7 M G) :
    Rows 1 (M.coeff 1) (M.coeff 2) (M.coeff 3) (M.coeff 4) (M.coeff 5)
      (G.coeff 1) (G.coeff 2) (G.coeff 3) (G.coeff 4) (G.coeff 5) (G.coeff 6) (-G.coeff 7) := by
  have hm (k : ℕ) (hk : 5 < k) := v.light_zero k hk
  have hg (k : ℕ) (hk : 7 < k) := v.aux_zero k hk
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
    simp (disch := decide) only [hm,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 7
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,zero_mul,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 8
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero,add_zero] at he
    linear_combination he
  · have he := v.row 9
    norm_num [Finset.sum_range_succ,Nat.choose,v.m0,v.g0] at he
    simp (disch := decide) only [hm,hg,zero_mul,mul_zero,add_zero] at he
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
    linear_combination (1/13)*he

end J2.Eightfold.Mother.Five
