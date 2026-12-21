module

import J2.ThreeNinetyOne.Eleven.ResponseReduce
public import J2.ThreeNinetyOne.Eleven.CubicCorrection

/-! # Vanishing of the two highest correction coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable [CharP K 7]

theorem times_frobenius (g f : K[X]) (hf : Agree 49 (GD.radial f) 0) :
    Agree 49 (GD.radial (f*g^7)) 0 := by
  rw [GD.radial,derivative_mul,derivative_pow,CharP.cast_eq_zero K 7,
    map_zero,zero_mul,zero_mul,mul_zero,add_zero,← mul_assoc]
  simpa only [zero_mul,GD.radial] using hf.mul (Agree.refl (g^7))

theorem high_zero (hf : Agree 49 (GD.radial f) 0) (hi : 47 ≤ i) (hi' : i ≤ 48) :
    (L 1*f).coeff i = 0 := by
  have hz (n : ℕ) (hn : 46 ≤ n) (hn' : n ≤ 48) : f.coeff n = 0 := by
    have he := hf.coeff (by omega : n < 49)
    rw [GD.radial_coeff,coeff_zero] at he
    apply (mul_eq_zero.mp he).resolve_left
    rw [CharP.cast_eq_zero_iff _ 7]
    interval_cases n <;> decide
  rw [linear,map_one,one_mul,add_mul,one_mul,coeff_add,hz i (by omega) hi',zero_add,
    show i = (i-1)+1 by omega,coeff_X_mul,hz _ (by omega) (by omega)]

def shift7 (K : Type*) [Field K] := 2*(X:K[X])+X^2+X^3

theorem correction_form : correction K = L 1^3*shift7 K^7 := by
  rw [correction,shift7,add_pow_char _ _ 7,add_pow_char _ _ 7,mul_pow,
    show (2:K[X])^7 = 2 by
      rw [show (2:K[X]) = 1+1 by ring,add_pow_char _ _ 7,one_pow]]
  ring

theorem top_linear (hh : Agree 49 (GD.radial h) 0) (hi : 47 ≤ i) (hi' : i ≤ 48)
    (a : K) :
    (481*(C a*h*L 1^19)*correction K).coeff i = 0 := by
  have hv := times_frobenius (L 1^3*shift7 K) h hh
  rw [correction_form,
    show 481*(C a*h*L 1^19)*(L 1^3*shift7 K^7) =
      C (481*a)*(L 1*(h*(L 1^3*shift7 K)^7)) by rw [map_mul,map_ofNat]; ring,
    coeff_C_mul,high_zero hv hi hi',mul_zero]

theorem top_square (hi : 47 ≤ i) (hi' : i ≤ 48) (a : K) (n : ℕ) :
    (C a*correction K*correction K*((n:K[X])*(L 1^3)^479)).coeff i = 0 := by
  have hv := times_frobenius (L 1^206*shift7 K^2) 1
    (by rw [GD.radial,derivative_one,mul_zero]; exact Agree.refl 0)
  rw [correction_form,
    show C a*(L 1^3*shift7 K^7)*(L 1^3*shift7 K^7)*((n:K[X])*(L 1^3)^479) =
      C (a*n)*(L 1*(1*(L 1^206*shift7 K^2)^7)) by rw [map_mul,map_natCast]; ring,
    coeff_C_mul,high_zero hv hi hi',mul_zero]

section
variable {k : Type*} [Field k] [CharZero k] {A : ValuationSubring k}
    [CharP (ResidueField A) 7] {u : Polynomial k} {U : Polynomial (ResidueField A)}

theorem derivative_19 (hu : RedPoly A u U)
    (he : Agree 49 (L (1:k)^1421) (1+7*u)) : Agree 49 (GD.radial U) 0 := by
  have ha := (red_line (Red.one A))
  have hd := ((red_mod A 203).const.mul (ha.pow 1420)).mul ha.radial
  have hh := (Agree.refl (C (7:k)⁻¹)).mul he.radial
  have h₇ : C (7:k)⁻¹*7 = (1:k[X]) := by
    rw [← map_ofNat C 7,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  have h₁ : C (7:k)⁻¹*GD.radial (L (1:k)^1421) =
      C ((203:ℕ):k)*L 1^1420*GD.radial (L 1) := by
    rw [GD.radial,derivative_pow,GD.radial]
    simp only [Nat.cast_ofNat,map_ofNat,show 1421-1 = 1420 from rfl]
    linear_combination 203*X*L (1:k)^1420*derivative (L 1)*h₇
  have h₂ : C (7:k)⁻¹*GD.radial (1+7*u) = GD.radial u := by
    simp [GD.radial,derivative_mul]
    linear_combination X*derivative u*h₇
  rw [h₁,h₂] at hh
  have hc := hu.radial.agree hd hh.symm
  simpa using hc
end

end DoublePlus

end J2.ThreeNinetyOne.Eleven
