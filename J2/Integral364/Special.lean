module

public import J2.Integral364.Lines

/-! # Normal form of a low remainder in characteristic nineteen -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharP K 19] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

theorem unit19 (n : ℕ) (h : ¬19 ∣ n) : (n:K) ≠ 0 :=
  fun e => h ((CharP.cast_eq_zero_iff K 19 n).mp e)

theorem Lines.nonzero19 (h : Lines a b c k l m n r) : k ≠ 0 := by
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
    have hm : m = 0 := eq_zero_of_pow_eq_zero (n := 2) (by apply mul_left_cancel₀ (unit19 (K := K) 84 (by decide)); linear_combination h₆)
    subst m
    have hn : n = 0 := eq_zero_of_pow_eq_zero (n := 2) (by apply mul_left_cancel₀ (unit19 (K := K) 96 (by decide)); linear_combination h₄)
    subst n
    have hr : r = 0 := eq_zero_of_pow_eq_zero (n := 2) (by apply mul_left_cancel₀ (unit19 (K := K) 108 (by decide)); linear_combination h₂)
    subst r
    exact h₀ (by ring)
  have hm : m = 0 := by
    apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ (unit19 (K := K) 156 (by decide)); linear_combination h₇
  subst m
  have ht : n = 0 := by
    apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ (unit19 (K := K) 168 (by decide)); linear_combination h₆
  subst n
  have hr : r = 0 := by
    apply mul_left_cancel₀ hn
    apply mul_left_cancel₀ (unit19 (K := K) 180 (by decide)); linear_combination h₅
  subst r
  exact pow_ne_zero 3 hn (by apply mul_left_cancel₀ (unit19 (K := K) 24 (by decide)); linear_combination -h₂)

def Special (a b c k m n r : K) : Prop :=
  ∃ d t : K, d ≠ 0 ∧ t ≠ 0 ∧ b = 2*d-a*t ∧ c = d*(a-t) ∧
  k = 18*d^2*t ∧ m = 2*k*d ∧ n = a*m ∧ r = 2*k*d*(b-d)

theorem Lines.special (h : Lines a b c k 0 m n r) : Special a b c k m n r := by
  have hk := h.nonzero19
  obtain ⟨h₇,h₆,h₅,h₄,_⟩ := h
  unfold line7 at h₇
  unfold line6 at h₆
  unfold line5 at h₅
  unfold line4 at h₄
  have hn : n = a*m := by
    apply mul_left_cancel₀ hk
    apply mul_left_cancel₀ (unit19 (K := K) 156 (by decide)); linear_combination h₇
  subst n
  obtain ⟨d,rfl⟩ : ∃ d, m = 2*k*d :=
    ⟨m/(2*k),(mul_div_cancel₀ m (show 2*k ≠ 0 by exact mul_ne_zero (unit19 2 (by decide)) hk)).symm⟩
  have hr : r = 2*k*d*(b-d) := by
    apply mul_left_cancel₀ hk
    apply mul_left_cancel₀ (unit19 (K := K) 168 (by decide)); linear_combination h₆
  subst r
  have he : k = 18*d*(a*d-c) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    apply mul_left_cancel₀ (unit19 (K := K) 20 (by decide)); linear_combination -h₅
  have hd : d ≠ 0 := by rintro rfl; exact hk (by rw [he]; ring)
  obtain ⟨t,rfl⟩ : ∃ t, c = d*(a-t) :=
    ⟨a-c/d,by rw [sub_sub_cancel,mul_div_cancel₀ c hd]⟩
  have ht : t ≠ 0 := by rintro rfl; exact hk (by rw [he]; ring)
  rw [show 18*d*(a*d-d*(a-t)) = 18*d^2*t by ring] at he
  subst k
  have hx : d^6*t^2 ≠ 0 := by simp [hd,ht]
  have hb : b = 2*d-a*t := by
    apply mul_left_cancel₀ hx
    apply mul_left_cancel₀ (unit19 (K := K) 124416 (by decide)); linear_combination h₄
  exact ⟨d,t,hd,ht,hb,rfl,rfl,rfl,rfl,rfl⟩

end J2.Integral364
