module

public import J2.ThreeEightyNine.SevenContract

/-! # Nonvanishing of the fourth coefficient of the normalized cubic root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Good

variable {K : Type*} [Field K]
    {f g l u : K[X]} {a b t J : K} {i j k n : ℕ}

local notation "L" => Good.linear

def fourth {R : Type*} [CommRing R] (f : R[X]) :=
  81*f.coeff 4 - 54*f.coeff 1*f.coeff 3 - 27*f.coeff 2^2 +
    45*f.coeff 1^2*f.coeff 2 - 10*f.coeff 1^4

theorem prod_row (f g : K[X]) (n : ℕ) :
    (f*g).coeff n = ∑ i ∈ Finset.range (n+1), f.coeff i*g.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => f.coeff i*g.coeff j)]

set_option maxHeartbeats 600000 in
theorem cubic (ha : a ≠ 0) (hb : b ≠ 0) (he : (L a^12*L b^14).coeff 23 = 0) :
    364*a^3 + 1092*a^2*b + 924*a*b^2 + 220*b^3 = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 9 ha) (pow_ne_zero 11 hb))
  rw [mul_zero]
  norm_num [prod_row,Finset.sum_range_succ,ElevenFive.coeff_linear,Nat.choose] at he
  linear_combination he

theorem biquadratic (a b : K) : fourth (L a*L b^5) =
    -10*a^4 + 25*a^3*b - 15*a^2*b^2 - 5*a*b^3 + 5*b^4 := by
  unfold fourth
  conv_lhs => rw [← pow_one (L a)]
  simp only [prod_row,Finset.sum_range_succ,Finset.sum_range_zero,ElevenFive.coeff_linear]
  norm_num [Nat.choose]
  ring

theorem Possible.nonzero [CharP K 23] (h : Possible f) : fourth f ≠ 0 := by
  cases h with
  | single a ha i hi hf =>
    rw [hf]
    have h₁ : (10:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 23]; decide
    have h₅ : (5:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 23]; decide
    have h₇ : (7:K) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 23]; decide
    rcases hi with rfl|rfl|rfl
    · rw [show fourth (L a^1) = -10*a^4 by
        simp only [fourth,ElevenFive.coeff_linear]; norm_num [Nat.choose]]
      exact mul_ne_zero (neg_ne_zero.mpr h₁) (pow_ne_zero _ ha)
    · rw [show fourth (L a^5) = 5*a^4 by
        simp only [fourth,ElevenFive.coeff_linear]; norm_num [Nat.choose]; ring]
      exact mul_ne_zero h₅ (pow_ne_zero _ ha)
    · rw [show fourth (L a^7) = -7*a^4 by
        simp only [fourth,ElevenFive.coeff_linear]; norm_num [Nat.choose]; ring]
      exact mul_ne_zero (neg_ne_zero.mpr h₇) (pow_ne_zero _ ha)
  | double a b ha hb hf he =>
    have hc := cubic ha hb he
    rw [hf,biquadratic]
    intro hw
    have hp : (23:K) = 0 := CharP.cast_eq_zero _ 23
    apply pow_ne_zero 6 hb
    linear_combination (-6*a^2-11*a*b-6*b^2)*hw+(-8*a^3-9*a^2*b+5*a*b^2-10*b^3)*hc+
      (124*a^6+524*a^5*b+675*a^4*b^2+357*a^3*b^3+355*a^2*b^4+355*a*b^5+97*b^6)*hp

end J2.ThreeEightyNine.Seven
