module

public import J2.Eleven372.Rows

/-! # Exclusion of degenerations of the clock in characteristic nineteen -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial
open scoped Classical

namespace Mother

variable {K : Type*} [Field K] [CharP K 19] {d a t u v w y z : K}

theorem unit (n : ℕ) [n.AtLeastTwo] (hn : n % 19 ≠ 0) :
    (ofNat(n) : K) ≠ 0 := by
  rw [← Nat.cast_ofNat,← Nat.cast_zero (R := K),Ne,CharP.natCast_eq_natCast _ 19]
  exact hn

theorem char : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19

theorem Rows.sevens (h : Rows d a t u v w y z) : (t+d)^7+t^7 = 0 := by
  have he := h.ends
  rw [char,zero_mul,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (unit 21 (by decide))

theorem Rows.apart (h : Rows d a t u v w y z) (hd : d ≠ 0) : a ≠ 0 := by
  rintro rfl
  have hs : (t+d)^7-t^7 = 0 := by
    linear_combination (-d)*h.r2 - 11*d^2*h.r3 - 7*d^4*h.r5 - 3*d^5*h.r6 - 2*d^6*h.r7 +
      (-2*d^7-14*d^6*t-42*d^5*t^2-9*d^5*y-385*d^4*t^3+18*d^4*w+
        245*d^3*t^4-27*d^3*v-420*d^2*t^5+18*d^2*u-14*d*t^6)*(char (K := K))
  have ht : t = 0 := eq_zero_of_pow_eq_zero (n := 7)
    ((mul_eq_zero.mp (show 2*t^7 = 0 by linear_combination h.sevens-hs)).resolve_left
      (unit 2 (by decide)))
  exact pow_ne_zero 7 hd (by simpa [ht] using h.sevens)

theorem Rows.boundary (h : Rows 0 a t u v w y z) :
    a = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 ∧ y = 0 ∧ z = 0 := by
  have ht : t = 0 := eq_zero_of_pow_eq_zero (n := 7)
    ((mul_eq_zero.mp (show 2*t^7 = 0 by linear_combination h.sevens)).resolve_left
      (unit 2 (by decide)))
  subst t
  obtain ⟨h₇,h₆,h₅,h₄,h₃,h₂,_⟩ := h
  simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_pow (by decide : 6 ≠ 0),
    zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0)] at h₇ h₆ h₅ h₄ h₃ h₂
  have ha : a = 0 := by
    by_contra hn
    have hu := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (unit 37 (by decide)) hn)
    rw [hu,mul_zero,zero_add] at h₃
    have hv := (mul_eq_zero.mp h₃).resolve_left (mul_ne_zero (unit 34 (by decide)) hn)
    rw [hv,mul_zero,zero_add] at h₄
    have hw := (mul_eq_zero.mp h₄).resolve_left (mul_ne_zero (unit 31 (by decide)) hn)
    rw [hw,mul_zero,zero_add] at h₅
    have hy := (mul_eq_zero.mp h₅).resolve_left (mul_ne_zero (unit 28 (by decide)) hn)
    rw [hy,mul_zero,zero_add] at h₆
    have hz := (mul_eq_zero.mp h₆).resolve_left (mul_ne_zero (unit 25 (by decide)) hn)
    rw [hz,mul_zero,zero_add] at h₇
    exact mul_ne_zero (unit 22 (by decide)) hn h₇
  subst a
  simp only [mul_zero,zero_mul,add_zero] at h₇ h₆ h₅ h₄ h₃
  exact ⟨rfl,rfl,(mul_eq_zero.mp h₃).resolve_left (unit 36 (by decide)),
    (mul_eq_zero.mp h₄).resolve_left (unit 33 (by decide)),
    (mul_eq_zero.mp h₅).resolve_left (unit 30 (by decide)),
    (mul_eq_zero.mp h₆).resolve_left (unit 27 (by decide)),
    (mul_eq_zero.mp h₇).resolve_left (unit 24 (by decide))⟩

end Mother

end J2.Eleven372
