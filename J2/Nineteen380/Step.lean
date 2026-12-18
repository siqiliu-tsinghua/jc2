module

public import J2.Nineteen380.Gap

/-! # The two possible indices in the square-root recurrence -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K] {f g φ : K[X]} {s u a b x : K}

theorem Window.linear (h : Window f g φ s u a b) : b = -2*s*u := by
  have hl := h.recurrence.coeff (by decide : 0+1 < 6)
  rw [coeff_add,coeff_zero,spin_coeff,spin_coeff,spin_coeff,spin_zero,h.base,h.center] at hl
  norm_num at hl
  linear_combination hl/3

theorem Window.step (h : Window f g φ s u a b) (n : ℕ) (hn : n < 4) :
    ((n:K)+2)*((n-1)*s^2-a)*φ.coeff (n+2) +
      (2-n)*((-2-2*n)*s*u*φ.coeff (n+1)+(3-n)*u^2*φ.coeff n) = 0 := by
  have hl := h.recurrence.coeff (by omega : n+1+1 < 6)
  rw [coeff_add,coeff_zero,spin_coeff,spin_coeff,spin_coeff,spin_coeff,h.linear] at hl
  push_cast at hl
  linear_combination hl

theorem Window.diagonal (h : Window f g φ s u a b) :
    a = s^2 ∨ a = 2*s^2 := by
  have h₄ := h.step 2 (by decide)
  have h₅ := h.step 3 (by decide)
  norm_num at h₄ h₅
  by_cases hv : φ.coeff 4 = 0
  · right
    rw [hv] at h₅
    apply mul_right_cancel₀ (h.gap hv)
    linear_combination -h₅/5
  left
  exact (sub_eq_zero.mp (h₄.resolve_right hv)).symm

theorem Window.regular (h : Window f g φ s u a b) : s ≠ 0 := by
  rintro rfl
  have ha : a = 0 := by simpa using h.diagonal
  have hl := h.step 0 (by decide)
  have hn : u ≠ 0 := fun hu => (h.motion hu).1 rfl
  norm_num [ha,h.base,hn] at hl

def Relation (φ : K[X]) (x : K) (r : ℕ) : Prop := ∀ n : ℕ, n < 4 →
    ((n:K)+2)*(n+2-r)*φ.coeff (n+2) +
      (2-n)*((-2-2*n)*x*φ.coeff (n+1)+(3-n)*x^2*φ.coeff n) = 0

theorem Window.normal (h : Window f g φ s u a b) {r : ℕ} (ha : a = (r-3:K)*s^2) :
    Relation φ (u/s) r := by
  intro n hn
  have hl := h.step n hn
  rw [ha] at hl
  have hs := h.regular
  field_simp
  linear_combination hl

end J2.Nineteen380
