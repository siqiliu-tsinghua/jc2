module

public import J2.Triple710.Law
public import J2.OneFortyFour.Symmetric

/-! # The two possible residues cannot cancel on a four-root clock -/

@[expose] public section
noncomputable section
namespace J2.Triple710
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {a b x y z J v t : K}

theorem incompatible (hx : x ≠ 0) (ht : t ≠ 0)
    (hs : a+b = -6*x^2) (hp : a*b = 3*x^4)
    (h₁ : 177147*J^2+918540*J*(a^2*t)+700700*(a^2*t)^2 = 0)
    (h₂ : 177147*J^2-918540*J*(b^2*t)+700700*(b^2*t)^2 = 0) : False := by
  have hsum : a^2+b^2 = 30*x^4 := by linear_combination (a+b-6*x^2)*hs-2*hp
  have hn : a^2+b^2 ≠ 0 := hsum.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
  have he : J = -(700700/918540)*(a^2-b^2)*t := by
    apply mul_left_cancel₀ (mul_ne_zero hn ht)
    linear_combination (h₁-h₂)/918540
  have hsq : 143*(a^2+b^2)^2+400*(a*b)^2 = 0 := by
    subst J
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination 243*h₁/175175
  rw [hsum,hp] at hsq
  exact pow_ne_zero 8 hx (by linear_combination hsq/132300)

theorem no_pair (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hj : J ≠ 0)
    (h : ∀ j : ℕ, 0 < j → j < 5 → 5*(a^j+b^j)-x^j = 4*(y^j+z^j))
    (h₁ : Law J ((a-b)^3*(a*(a-x))) v)
    (h₂ : Law J ((b-a)^3*(b*(b-x))) (-v)) : False := by
  obtain ⟨hs,hp⟩ := OneFortyFour.symmetric ha hb h
  have ht := mul_ne_zero (pow_ne_zero 6 (sub_ne_zero.mpr hab)) (pow_ne_zero 5 (h₁.ne hj))
  unfold Law at h₁ h₂
  apply incompatible (J := J) hx ht hs hp
  · linear_combination h₁
  · rw [show b-a = -(a-b) by ring] at h₂
    linear_combination h₂

end J2.Triple710
