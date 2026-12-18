module

public import J2.Eleven372.Project

/-! # The two incompatible endpoint relations at nineteen -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

open IsLocalRing Good

namespace Mother
variable {K : Type*} [Field K] [CharP K 19] {p q m n : K}

theorem incompatible (hm : m = 3 ∨ m = -1) (hn : n = 3 ∨ n = -1) :
    m^7+n^7 ≠ 0 := by
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
  · convert unit (K := K) 4374 (by decide) using 1
    ring
  · convert unit (K := K) 2186 (by decide) using 1
    ring
  · convert unit (K := K) 2186 (by decide) using 1
    ring
  convert neg_ne_zero.mpr (unit (K := K) 2 (by decide)) using 1
  ring

theorem third (hq : q ≠ 0) (hs : (p+q)^7+q^7 = 0)
    (hm : m = 3 ∨ m = -1) (hn : n = 3 ∨ n = -1)
    (he : m*(p+q)^2+n*(-q)^2 = 0) : False := by
  have hr : (p+q)^7 = (-q)^7 := by linear_combination hs
  have hh := congrArg (fun c => c^7) (eq_neg_of_add_eq_zero_left he)
  have hd : ((p+q)^2)^7 = ((-q)^2)^7 := by
    rw [← pow_mul,← pow_mul,show 2*7 = 7*2 by decide,pow_mul,pow_mul,hr]
  simp only [mul_pow,hd] at hh
  apply incompatible hm hn
  apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero 7 (neg_ne_zero.mpr hq)))
  linear_combination hh

theorem fourth (hp : p ≠ 0) (hq : q ≠ 0) (hs : (p+q)^7+q^7 = 0)
    (he : (-3)*(5*q-p+1)^19*(p+q)^28+(-3)*(-(5*(p+q)+p+1))^19*(-q)^28 = 0) :
    False := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hr : (p+q)^28 = (-q)^28 := by
    rw [show 28 = 7*4 by decide,pow_mul,pow_mul,show (p+q)^7 = (-q)^7 by linear_combination hs]
  rw [hr,← add_mul,← mul_add] at he
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr hq)))).resolve_left (neg_ne_zero.mpr (unit 3 (by decide)))
  rw [← add_pow_char _ _ 19] at hh
  have ht := eq_zero_of_pow_eq_zero hh
  exact mul_ne_zero (unit 7 (by decide)) hp (by linear_combination -ht)

end Mother

variable {K : Type*} [Field K] {A : ValuationSubring K} [CharP (ResidueField A) 19]
    {s t w z v x y J a b : K} {m n p q : ResidueField A}

theorem compare_third (hq : q ≠ 0) (hs : (p+q)^7+q^7 = 0)
    (hm : m = 3 ∨ m = -1) (hn : n = 3 ∨ n = -1)
    (ha : Red A a p) (hb : Red A b q)
    (h₀ : Red A (v^19*(-b)^2/(J/19)^3) m)
    (h₁ : Red A ((-v)^19*(a+b)^2/(J/19)^3) n) : False := by
  apply Mother.third hq hs hm hn
  exact ((h₀.mul ((ha.add hb).pow 2)).add (h₁.mul (hb.neg.pow 2))).eq (Red.zero _) (by ring)

omit [CharP (ResidueField A) 19] in
theorem compare_weight (h₀ : Red A (w^19*s^9/(J/19)^4) (-3))
    (h₁ : Red A (z^19*t^9/(J/19)^4) (-3)) (h₂ : 2*s*v = x*w) (h₃ : 2*t*(-v) = y*z)
    (hs : Red A s m) (ht : Red A t n) (hx : Red A x p) (hy : Red A y q) :
    (-3)*p^19*n^28+(-3)*q^19*m^28 = 0 := by
  apply (((h₀.mul (hx.pow 19)).mul (ht.pow 28)).add
    ((h₁.mul (hy.pow 19)).mul (hs.pow 28))).eq (Red.zero _)
  calc
    _ = ((x*w)^19*s^9*t^28+(y*z)^19*t^9*s^28)/(J/19)^4 := by ring
    _ = 0 := by rw [← h₂,← h₃];ring

theorem compare_fourth (hp : p ≠ 0) (hq : q ≠ 0) (hs : (p+q)^7+q^7 = 0)
    (ha : Red A a p) (hb : Red A b q)
    (h₀ : Red A (w^19*(-b)^9/(J/19)^4) (-3))
    (h₁ : Red A (z^19*(a+b)^9/(J/19)^4) (-3))
    (h₂ : 2*(-b)*v = (5*b-a+1)*w) (h₃ : 2*(a+b)*(-v) = -(5*(a+b)+a+1)*z) :
    False := by
  apply Mother.fourth hp hq hs
  exact compare_weight h₀ h₁ h₂ h₃ hb.neg (ha.add hb)
    ((((Red.ofNat A 5).mul hb).sub ha).add (Red.one _))
    ((((Red.ofNat A 5).mul (ha.add hb)).add ha).add (Red.one _)).neg

end J2.Eleven372
