module

public import J2.TwoTwenty.Frobenius

/-! # Three homogeneous conditions from the even and odd blocks of the moment matrix -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour.Nine
open Polynomial TwoTwenty

variable {R S : Type*} [CommRing R] [CommRing S] {k : ℕ → R}

def pair (a b c : R) := a*c-b*b
def tail (b c d e : R) := c*d*e+c*d*e-(b*e*e+d*d*d)
def triple (a b c d e : R) := pair a b c*e+tail a b c d

/-- In order six the unknown last entry multiplies the order-five relation. -/
structure Singular (k : ℕ → R) : Prop where
  four : pair (k 5) (k 6) (k 7)*pair (k 6) (k 7) (k 8) = 0
  five : pair (k 6) (k 7) (k 8)*triple (k 5) (k 6) (k 7) (k 8) (k 9) = 0
  six : triple (k 5) (k 6) (k 7) (k 8) (k 9)*tail (k 6) (k 7) (k 8) (k 9) = 0

theorem Singular.congr {l : ℕ → R} (h : Singular k) (he : ∀ i < 10, k i = l i) :
    Singular l := by
  obtain ⟨h₄,h₅,h₆⟩ := h
  constructor <;> simp only [← he _ (by decide : 5 < 10),← he _ (by decide : 6 < 10),
    ← he _ (by decide : 7 < 10),← he _ (by decide : 8 < 10),← he _ (by decide : 9 < 10)]
  · exact h₄
  · exact h₅
  · exact h₆

theorem Singular.map (h : Singular k) (φ : R →+* S) : Singular (fun i => φ (k i)) := by
  constructor
  · simpa only [pair,map_mul,map_sub,map_zero] using congrArg φ h.four
  · simpa only [triple,pair,tail,map_mul,map_sub,map_add,map_zero] using congrArg φ h.five
  · simpa only [triple,pair,tail,map_mul,map_sub,map_add,map_zero] using congrArg φ h.six

theorem Singular.of_map (φ : R →+* S) (hi : Function.Injective φ)
    (h : Singular (fun i => φ (k i))) : Singular k := by
  constructor <;> apply hi <;> simp only [triple,pair,tail,map_mul,map_sub,map_add,map_zero]
  · exact h.four
  · exact h.five
  · exact h.six

variable {E : Type*} [Field E] {p : Polynomial E}

theorem Singular.dilate (h : Singular p.coeff) (a : E) : Singular (Good.dilate a p).coeff := by
  constructor <;> simp only [Good.coeff_dilate]
  · have he := h.four
    unfold pair at he ⊢
    linear_combination a^26*he
  · have he := h.five
    unfold triple pair tail at he ⊢
    linear_combination a^35*he
  · have he := h.six
    unfold triple pair tail at he ⊢
    linear_combination a^45*he

local notation "L" => Good.linear

theorem Singular.family [CharP E 31] {a b : E} {m n : ℕ} (h : Singular p.coeff)
    (hk : p.coeff 0 = 1) (ha : a ≠ 0) (hf : GD.Agree 31 (p^3) (L a^m*L b^n)) :
    Singular (TwoTwenty.family (m*21%31) (n*21%31) (b/a)).coeff := by
  have hh := Good.agree_stretch hf a⁻¹
  change GD.Agree 31 (Good.dilate a⁻¹ (p^3)) (Good.dilate a⁻¹ (L a^m*L b^n)) at hh
  rw [map_pow,map_mul,map_pow,map_pow,dilate_linear,dilate_linear,mul_inv_cancel₀ ha,
    ← div_eq_mul_inv] at hh
  have hz : (Good.dilate a⁻¹ p).coeff 0 = 1 := by simp [Good.coeff_dilate,hk]
  have he := (power31 hz hh 21).trans (family_power m n 21 (b/a))
  rw [show 3*21%31 = 1 by rfl,pow_one] at he
  exact (h.dilate _).congr fun i hi => he.coeff (by omega : i < 31)

end J2.ThreeFortyFour.Nine
