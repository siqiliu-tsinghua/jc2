module

public import J2.Twenty375.Mother.Resultant

/-! # The symmetric trace of the two possible off-center ratios -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Poles Residue CoupledNines

namespace Mother

variable {K : Type*} [Field K] {F S M : K[X]} {a b c d p q r x : K} {i j : ℕ}

open Check Good IsLocalRing

def slope (r : K) :=
  r+1+(r-1)^2*Horner.val r linear*(Horner.val r offset)⁻¹

def shade (r : K) := (slope r)^2*r⁻¹-2

def pairSum (u : K) : ℕ → K
  | 0 => 2
  | 1 => u
  | n+2 => u*pairSum u (n+1)-pairSum u n

def tone (r : K) := r^15*pairSum (shade r) 11

def allow (r z : K) : Prop := z = r^15 ∨ z^2-tone r*z+(r^15)^2 = 0

theorem pairSum_eq (h : a*b = 1) (n : ℕ) : pairSum (a+b) n = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pairSum]; ring
  | one => simp [pairSum]
  | more n ih ih' =>
    rw [pairSum,ih,ih',pow_succ a (n+1),pow_succ b (n+1),pow_succ,pow_succ b]
    linear_combination (a^n+b^n)*h

theorem off (ha : a ≠ 0) (hb : b ≠ 0) (hr : a*b = r) (hs : a+b = slope r) :
    allow r (r^15*(a/b)^11) := by
  have ht : a/b*(b/a) = 1 := by field_simp
  have hh : shade r = a/b+b/a := by
    rw [shade,← hs,← hr]
    field_simp
    ring
  right
  rw [tone,hh,pairSum_eq ht]
  have hx : (a/b)^11*(b/a)^11 = 1 := by rw [← mul_pow,ht,one_pow]
  linear_combination -(r^15)^2*hx

variable {O : ValuationSubring K} {z : K} {t u : ResidueField O}

theorem slope_eq (h : Horner.val r linear*((r-1)^2*d)+Horner.val r offset = 0)
    (hd : d ≠ 0) (ho : Horner.val r offset ≠ 0) :
    slope r = r+1-d⁻¹ := by
  rw [slope,sub_eq_add_neg]
  field_simp
  linear_combination h

theorem reduce_tone (h : Red O r t) (ht : t ≠ 0) (ho : Horner.val t offset ≠ 0) :
    Red O (tone r) (tone t) := by
  have h₁ := Red.one O
  have h₂ : Red O (2:K) 2 := by simpa using Red.nat O 2
  have hs : Red O (slope r) (slope t) :=
    (h.add h₁).add ((((h.sub h₁).pow 2).mul (Horner.red h linear)).mul
      ((Horner.red h offset).inv ho))
  have hh : Red O (shade r) (shade t) := (((hs.pow 2).mul (h.inv ht)).sub h₂)
  have hp (n : ℕ) : Red O (pairSum (shade r) n) (pairSum (shade t) n) := by
    induction n using Nat.twoStepInduction with
    | zero => exact h₂
    | one => exact hh
    | more _ ih ih' => exact (hh.mul ih').sub ih
  exact (h.pow 15).mul (hp 11)

theorem reduce_allow (h : Red O r t) (ht : t ≠ 0) (ho : Horner.val t offset ≠ 0)
    (hu : Red O z u) (ha : allow r z) : allow t u := by
  rcases ha with rfl|he
  · exact .inl (hu.unique (h.pow 15))
  exact .inr ((((hu.pow 2).sub ((reduce_tone h ht ho).mul hu)).add
    ((h.pow 15).pow 2)).of_eq_zero he)

end Mother

end J2.Twenty375
