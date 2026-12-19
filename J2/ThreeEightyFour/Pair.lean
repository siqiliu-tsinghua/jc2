module

public import J2.ThreeEightyFour.Angle
import J2.OneFortyFour.Symmetric

/-! # Opposite tenth coefficients are incompatible with the four moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K]
    {a b p q j k x y z J v : K}

private theorem incompatible (hx : x ≠ 0) (hs : p+q = -6*x^2) (hp : p*q = 3*x^4)
    (hj : spectrum j = 0) (hk : spectrum k = 0) (he : p^2*j+q^2*k = 0) : False := by
  have hl : p^2+q^2-10*p*q = 0 := by linear_combination (p+q-6*x^2)*hs-12*hp
  have hn : p*q ≠ 0 := hp.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx))
  apply separate hj hk
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination (q^2*j+p^2*k)*he-j*k*(p^2+q^2+10*p*q)*hl

theorem no_pair (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hj : J ≠ 0)
    (h : ∀ i : ℕ, 0 < i → i < 5 → 5*(a^i+b^i)-x^i = 4*(y^i+z^i))
    (h₁ : Law J ((a-b)^3*(a*(a-x))) v)
    (h₂ : Law J ((b-a)^3*(b*(b-x))) (-v)) : False := by
  obtain ⟨hs,hp⟩ := OneFortyFour.symmetric ha hb h
  have ht := mul_ne_zero (pow_ne_zero 6 (sub_ne_zero.mpr hab)) (pow_ne_zero 5 (h₁.ne hj))
  obtain ⟨j,hj',he₁⟩ := h₁
  obtain ⟨k,hk',he₂⟩ := h₂
  rw [show b-a = -(a-b) by ring] at he₂
  apply incompatible hx hs hp hj' hk'
  apply mul_left_cancel₀ ht
  linear_combination (he₂-he₁)/5

end J2.ThreeEightyFour.Half
