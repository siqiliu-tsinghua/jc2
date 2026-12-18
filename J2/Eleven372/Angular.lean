module

public import J2.Eleven372.Boundary
public import J2.Good.Closed
public import J2.Good.Polynomial
public import J2.Eleven.Terminal
public import J2.GD.Jet.Coefficient
public import J2.Residue.NextAmplitude

/-! # Reduction of the two angular amplitudes at a common place -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

namespace Angular
variable {K : Type*} [Field K] {f g l : K[X]} {i j k : ℕ}
    {A : ValuationSubring K} {x y d : K}

def gap (f g : K[X]) := (f^4-g^3).coeff 19

theorem scale_gap {F G : K[X]} (a : K) :
    gap (Good.dilate a F) (Good.dilate a G) = gap F G*a^19 := by
  rw [gap,← map_pow,← map_pow,← map_sub,coeff_dilate,gap]

theorem binomial_gap (a : K) (i j : ℕ) :
    gap (Good.linear a^i) (Good.linear a^j) =
    (((i*4).choose 19:K)-((j*3).choose 19:K))*a^19 := by
  rw [gap,← pow_mul,← pow_mul,coeff_sub,Eleven.coeff_linear,Eleven.coeff_linear,sub_mul]

theorem jet_reduction [CharZero K] [CharP (ResidueField A) 19] {a : ResidueField A}
    (hf : RedPoly A (Good.dilate d f) (Good.linear a^i))
    (hl : GD.Jet 1 3 5 f l) (hk : k*3 = i*1+19*j) (n : ℕ) (hn : n < 5) :
    Red A (l.coeff n*d^n) ((k.choose n:ResidueField A)*a^n) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨b,hb⟩ := Eleven.third_unit (R := A)
  have hb' : ((3:ℕ):A)*b = 1 := by simpa using hb
  have h₁ : GD.Jet 1 3 5 (F.map A.subtype) (Good.dilate d l) := by
    rw [hF];exact jet_dilate hl d
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h₂ : GD.Jet 1 3 5 (F.map (residue A)) (Good.linear a^k) := by
    have ht : GD.Jet 1 3 5 ((1+X : Polynomial (ResidueField A))^i) ((1+X)^k) :=
      binomial (by decide) hk (by decide)
    rw [hf]
    simpa only [map_pow,map_add,map_one,dilate_X,Good.linear] using jet_dilate ht a
  exact ⟨_,(approx_coeff _ F hb' h₁ n hn).trans (coeff_dilate d l n),
    (approx_coeff _ F hb' h₂ n hn).trans (Eleven.coeff_linear a k n)⟩

theorem ratio {a b : ResidueField A}
    (hx : Red A (x*d^i) a) (hy : Red A (y*d^19) b) (hb : b ≠ 0) :
    Red A (x^19/y^i) (a^19/b^i) := by
  have hn := hy.ne hb
  have hv := left_ne_zero_of_mul hn
  apply (hx.pow 19).divide (hy.pow i) (pow_ne_zero _ hb)
  field_simp
  ring

theorem negative [CharP K 19] : (-3:K)^19 = -3 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  change frobenius K 19 (-3) = -3
  rw [map_neg,map_ofNat]

theorem first [CharP K 19] (a : K) (ha : a ≠ 0) :
    gap (Good.linear a^2) (Good.linear a^9) = -a^19 ∧
    (((7:ℕ).choose 3:K)*a^3)^19/(-a^19)^3 = 3 ∧
    (((7:ℕ).choose 4:K)*a^4)^19/(-a^19)^4 = -3 := by
  have h₃ : ((7:ℕ).choose 3:K) = -3 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.factorial]
    linear_combination 2*(Mother.char (K := K))
  have h₄ : ((7:ℕ).choose 4:K) = -3 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.factorial]
    linear_combination 2*(Mother.char (K := K))
  have h : (((2*4:ℕ).choose 19:K)-((9*3:ℕ).choose 19:K)) = -1 := by
    rw [show (2*4:ℕ).choose 19 = 0 by decide +kernel,Nat.cast_zero,zero_sub,neg_inj]
    rw [← Nat.cast_one (R := K),CharP.natCast_eq_natCast K 19,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rw [binomial_gap,h,h₃,h₄,mul_pow,mul_pow,negative]
  refine ⟨by ring,(div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ ha)))).mpr ?_,
    (div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ ha)))).mpr ?_⟩ <;> ring

theorem second [CharP K 19] (a : K) (ha : a ≠ 0) :
    gap (Good.linear a^7) (Good.linear a^3) = a^19 ∧
    (((15:ℕ).choose 3:K)*a^3)^19/(a^19)^3 = -1 ∧
    (((15:ℕ).choose 4:K)*a^4)^19/(a^19)^4 = -3 := by
  have h₃ : ((15:ℕ).choose 3:K) = -1 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.factorial]
    linear_combination 24*(Mother.char (K := K))
  have h₄ : ((15:ℕ).choose 4:K) = -3 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.factorial]
    linear_combination 72*(Mother.char (K := K))
  have h : (((7*4:ℕ).choose 19:K)-((3*3:ℕ).choose 19:K)) = 1 := by
    rw [show (3*3:ℕ).choose 19 = 0 by decide +kernel,Nat.cast_zero,sub_zero]
    rw [← Nat.cast_one (R := K),CharP.natCast_eq_natCast K 19,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rw [binomial_gap,h,h₃,h₄,mul_pow,mul_pow,negative]
  refine ⟨by ring,(div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha))).mpr ?_,
    (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha))).mpr ?_⟩ <;> ring

end Angular

end J2.Eleven372
