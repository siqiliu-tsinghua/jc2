module

public import J2.OneFortyFour.Moments
public import J2.Poles.Triple

/-! # Eliminating the residual quadratic and comparing the two fifth powers -/

@[expose] public section
namespace J2.OneFortyFour
open Poles

variable {K : Type*} [Field K] [CharZero K] {A B L R a b x y z J v t : K}

theorem eliminate (hb : B ≠ 0)
    (h₁ : 5*A-x = 4*L)
    (h₂ : 5*(A^2-2*B)-x^2 = 4*(L^2-2*R))
    (h₃ : 5*(A^3-3*A*B)-x^3 = 4*(L^3-3*L*R))
    (h₄ : 5*(A^4-4*A^2*B+2*B^2)-x^4 = 4*(L^4-4*L^2*R+2*R^2)) :
    A^2-2*A*x+9*x^2 = 0 ∧ 2*B-A*x+3*x^2 = 0 := by
  have hl : L = (5*A-x)/4 := by linear_combination -h₁/4
  subst L
  have hr : R = 5*(A^2-2*A*x+8*B+x^2)/32 := by linear_combination h₂/8
  subst R
  have hn : A ≠ x := by
    rintro rfl
    exact pow_ne_zero 2 hb (by linear_combination -2*h₄/5)
  have he : 8*B-A^2-2*A*x+3*x^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination 32*h₃/15
  have hp : A^2-2*A*x+9*x^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hn))
    linear_combination -64*h₄/5 + (25*A^2-22*A*x-8*B-3*x^2)*he/2
  exact ⟨hp,by linear_combination (he+hp)/4⟩

theorem symmetric (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ j : ℕ, 0 < j → j < 5 → 5*(a^j+b^j)-x^j = 4*(y^j+z^j)) :
    a*(a-x)+b*(b-x) = -6*x^2 ∧ a*(a-x)*(b*(b-x)) = 3*x^4 := by
  obtain ⟨he,hp⟩ := eliminate (A := a+b) (L := y+z) (R := y*z) (x := x) (mul_ne_zero ha hb)
    (by linear_combination h 1 (by decide) (by decide))
    (by linear_combination h 2 (by decide) (by decide))
    (by linear_combination h 3 (by decide) (by decide))
    (by linear_combination h 4 (by decide) (by decide))
  constructor
  · linear_combination he-hp
  · linear_combination -x^2*he/4+(2*a*b-(a+b)*x-x^2)*hp/4

theorem incompatible (hx : x ≠ 0) (hj : J ≠ 0) (ht : t ≠ 0)
    (hs : a+b = -6*x^2) (hp : a*b = 3*x^4)
    (h₁ : 3*J^2+60*J*(a^2*t)+100*(a^2*t)^2 = 0)
    (h₂ : 3*J^2-60*J*(b^2*t)+100*(b^2*t)^2 = 0) : False := by
  have hsum : a^2+b^2 = 30*x^4 := by linear_combination (a+b-6*x^2)*hs-2*hp
  have hn : a^2+b^2 ≠ 0 := hsum.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
  have he : J = -(5/3)*(a^2-b^2)*t := by
    apply mul_left_cancel₀ (mul_ne_zero hn ht)
    linear_combination (h₁-h₂)/60
  have hsq : (a^2+b^2)^2+8*(a*b)^2 = 0 := by
    subst J
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination 3*h₁/25
  rw [hsum,hp] at hsq
  exact pow_ne_zero 8 hx (by linear_combination hsq/972)

theorem no_pair (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hj : J ≠ 0)
    (h : ∀ j : ℕ, 0 < j → j < 5 → 5*(a^j+b^j)-x^j = 4*(y^j+z^j))
    (h₁ : TripleLaw J ((a-b)^3*(a*(a-x))) v)
    (h₂ : TripleLaw J ((b-a)^3*(b*(b-x))) (-v)) : False := by
  obtain ⟨hs,hp⟩ := symmetric ha hb h
  have ht := mul_ne_zero (pow_ne_zero 6 (sub_ne_zero.mpr hab)) (pow_ne_zero 5 (h₁.ne hj))
  unfold TripleLaw at h₁ h₂
  apply incompatible hx hj ht hs hp
  · linear_combination h₁
  · rw [show b-a = -(a-b) by ring] at h₂
    linear_combination h₂

end J2.OneFortyFour
