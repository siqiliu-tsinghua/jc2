module

public import J2.Integral364.Param

/-! # The low coefficients after centering the linear quotient -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

structure Lines (a b c k l m n r : K) : Prop where
  e7 : line7 a b c k l m n r = 0
  e6 : line6 a b c k l m n r = 0
  e5 : line5 a b c k l m n r = 0
  e4 : line4 a b c k l m n r = 0
  e3 : line3 a b c k l m n r = 0
  e2 : line2 a b c k l m n r = 0
  e1 : line1 a b c k l m n r = 0
  last : line0 a b c k l m n r ≠ 0

omit [CharZero K] in
theorem extract (h : eqn (cube a b c) (tail a b c k l m n r) (small k l m) = C J)
    (hj : J ≠ 0) : Lines a b c k l m n r := by
  rw [expand_eqn] at h
  have e0 := congrArg (fun f : K[X] => f.coeff 0) h
  have e1 := congrArg (fun f : K[X] => f.coeff 1) h
  have e2 := congrArg (fun f : K[X] => f.coeff 2) h
  have e3 := congrArg (fun f : K[X] => f.coeff 3) h
  have e4 := congrArg (fun f : K[X] => f.coeff 4) h
  have e5 := congrArg (fun f : K[X] => f.coeff 5) h
  have e6 := congrArg (fun f : K[X] => f.coeff 6) h
  have e7 := congrArg (fun f : K[X] => f.coeff 7) h
  norm_num [coeff_add,coeff_C_mul_X_pow,coeff_C] at e0 e1 e2 e3 e4 e5 e6 e7
  exact ⟨e7,e6,e5,e4,e3,e2,e1,e0.trans_ne hj⟩

theorem Lines.nonzero (h : Lines a b c k l m n r) : k ≠ 0 := by
  rintro rfl
  obtain ⟨h₇,h₆,h₅,h₄,_,h₂,_,h₀⟩ := h
  unfold line7 at h₇
  unfold line6 at h₆
  unfold line5 at h₅
  unfold line4 at h₄
  unfold line2 at h₂
  unfold line0 at h₀
  by_cases hn : l = 0
  · subst l
    have hm : m = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h₆/84)
    subst m
    have hn : n = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h₄/96)
    subst n
    have hr : r = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h₂/108)
    subst r
    exact h₀ (by ring)
  have hm : m = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h₇/156
  subst m
  have ht : n = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h₆/168
  subst n
  have hr : r = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h₅/180
  subst r
  exact pow_ne_zero 3 hn (by linear_combination -h₂/24)

theorem no_pair (hd : d ≠ 0) (he : a^2+a*d+a+3*d = 0)
    (hg : -11*a^3-29*a^2*d+7*a^2-33*a*d+18*d^2-18*d = 0)
    (hh : -12*a^3*d+17*a^3-5*a^2*d+5*a^2+2*a*d^2-7*a*d-144*d^2 = 0) : False := by
  have ha : a ≠ 0 := by rintro rfl; exact hd (by linear_combination he/3)
  have hu : a^4+6*a^3+12*a^2+14*a+3 = 0 := by
    apply mul_left_cancel₀ (show 18*a ≠ 0 by simp [ha])
    linear_combination (a+3)^2*hg-(-29*a^3-138*a^2+18*a*d-135*a+54*d-54)*he
  have hv : 2*a^4+12*a^3+5*a^2-10*a-13 = 0 := by
    apply mul_left_cancel₀ (show 6*a^2 ≠ 0 by simp [ha])
    linear_combination (a+3)^2*hh-(-12*a^4-43*a^3+2*a^2*d+120*a^2-138*a*d+123*a-432*d)*he
  exact one_ne_zero (α := K) (by
    linear_combination ((2*a^3+12*a^2+3*a-18)*hu-(a^3+6*a^2+11*a+10)*hv)/76)

theorem obstruction (hd : d ≠ 0) (ht : t ≠ 0)
    (he : a^2*t+a*d+a*t^2+3*d*t = 0)
    (hg : -11*a^3*t-29*a^2*d+7*a^2*t^2-33*a*d*t+18*d^2-18*d*t^2 = 0)
    (hh : -12*a^3*d+17*a^3*t^2-5*a^2*d*t+5*a^2*t^3+2*a*d^2-7*a*d*t^2-144*d^2*t = 0) :
    False := by
  refine no_pair (a := a/t) (div_ne_zero hd (pow_ne_zero 2 ht)) ?_ ?_ ?_
  · field_simp; linear_combination he
  · field_simp; linear_combination hg
  field_simp; linear_combination hh

end J2.Integral364
