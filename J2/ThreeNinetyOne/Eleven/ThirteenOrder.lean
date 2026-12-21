module

public import J2.ThreeNinetyOne.Eleven.ThirteenMoment

/-! # The gap in the scaled cube eliminates the first residue of seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Fold
local notation "L" => Good.linear
variable {δ : K} {S T Q : ResidueField O}

/-- Scale the small coefficients about the multiple zero of the reduction. -/
def normalized (δ : K) (f : K[X]) :=
  C (δ^13) * Good.dilate δ⁻¹ (shift f)

theorem normalized_coeff (hδ : δ ≠ 0) (f : K[X]) (hi : i ≤ 13) :
    (normalized δ f).coeff i = δ^(13-i)*(shift f).coeff i := by
  rw [normalized,coeff_C_mul,coeff_dilate,inv_pow,
    show δ^13 = δ^(13-i)*δ^i by rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp

theorem cube_coeff (hδ : δ ≠ 0) (f : K[X]) (hi : i ≤ 39) :
    (normalized δ f^3).coeff i = δ^(39-i)*(shift f^3).coeff i := by
  rw [normalized,mul_pow,← map_pow,← map_pow,← pow_mul,show 13*3 = 39 from rfl,
    coeff_C_mul,coeff_dilate,inv_pow,
    show δ^39 = δ^(39-i)*δ^i by rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp

theorem lower (hn : δ ≠ 0) (hs : Red O δ⁻¹ 0)
    (h : Red O (δ^j*a) A) (hi : i < j) : Red O (δ^i*a) 0 := by
  have ht : δ^i = (δ⁻¹)^(j-i)*δ^j := by
    conv => rhs; rhs; rw [show j = j-i+i by omega,pow_add]
    rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]
  rw [ht,mul_assoc]
  simpa only [zero_pow (by omega : j-i ≠ 0),zero_mul] using (hs.pow (j-i)).mul h

variable [CharP (ResidueField O) 7]

theorem order (y : Setup O f g h u v z c e U V Z) (ha : Agree 49 h r)
    (hr : RedPoly O r (L 1^40)) (hn : δ ≠ 0) (hs : Red O δ⁻¹ 0)
    (hδ : Red O (δ^14*7) D) (hd : RedPoly O (C (δ^2)*(r-L 1^40)) (ray S T A B Q))
    (hf : RedPoly O (normalized δ f) F) :
    D = 0 ∧ (∀ i, 26 ≤ i → i < 35 → (F^3).coeff i = 0) ∧ (F^3).coeff 25 = S^7 := by
  have hc (i) (hi : i ≤ 39) :
      Red O (δ^(39-i)*(shift f^3).coeff i) ((F^3).coeff i) := by
    rw [← cube_coeff hn f hi]
    exact (hf.pow 3).coeff i
  have hm (j : ℕ) := moments (j:=j) y ha hr hδ hd
  have he := (hm 18 le_rfl (by decide)).unique
    (lower hn hs (hc 18 (by decide)) (by decide))
  rw [at18] at he
  have hd0 := (mul_eq_zero.mp he).resolve_left (char_ne 25 (by decide))
  refine ⟨hd0,fun i hi hi' =>
    (hc i (by omega)).unique (lower hn hs (hm i (by omega) hi') (by omega)),?_⟩
  have hq := (hc 25 (by decide)).unique (hm 25 (by decide) (by decide))
  rwa [at25,hd0,mul_zero,sub_zero] at hq

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
