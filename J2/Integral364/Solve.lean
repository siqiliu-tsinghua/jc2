module

public import J2.Integral364.Lines

/-! # Elimination in the centered linear quotient -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

set_option maxHeartbeats 1200000 in
theorem impossible (h : Lines a b c k 0 m n r) : False := by
  have hk := h.nonzero
  obtain ⟨h₇,h₆,h₅,h₄,h₃,h₂,h₁,_⟩ := h
  unfold line7 at h₇
  unfold line6 at h₆
  unfold line5 at h₅
  unfold line4 at h₄
  unfold line3 at h₃
  unfold line2 at h₂
  unfold line1 at h₁
  have hn : n = a*m := by
    apply mul_left_cancel₀ hk
    linear_combination h₇/156
  subst n
  obtain ⟨d,rfl⟩ : ∃ d, m = 2*k*d :=
    ⟨m/(2*k),(mul_div_cancel₀ m (show 2*k ≠ 0 by simp [hk])).symm⟩
  have hr : r = 2*k*d*(b-d) := by
    apply mul_left_cancel₀ hk
    linear_combination h₆/168
  subst r
  have he : k = 18*d*(a*d-c) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination -h₅/20
  have hd : d ≠ 0 := by rintro rfl; exact hk (by rw [he]; ring)
  obtain ⟨t,rfl⟩ : ∃ t, c = d*(a-t) :=
    ⟨a-c/d,by rw [sub_sub_cancel,mul_div_cancel₀ c hd]⟩
  have ht : t ≠ 0 := by rintro rfl; exact hk (by rw [he]; ring)
  rw [show 18*d*(a*d-d*(a-t)) = 18*d^2*t by ring] at he
  subst k
  have hx : d^6*t^2 ≠ 0 := by simp [hd,ht]
  have hb : b = 2*d-a*t := by
    apply mul_left_cancel₀ hx
    linear_combination h₄/124416
  subst b
  refine obstruction (a := a) hd ht ?_ ?_ ?_
  · apply mul_left_cancel₀ hx
    linear_combination -h₃/132192
  · apply mul_left_cancel₀ hx
    linear_combination h₂/7776
  apply mul_left_cancel₀ hx
  linear_combination h₁/7776

end J2.Integral364
