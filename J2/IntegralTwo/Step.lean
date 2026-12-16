module

public import J2.IntegralTwo.Gap

/-! # The only possible resonances of the square-root recurrence -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable {f g z e φ ψ : Polynomial K}

variable [CharZero K]

theorem Window.linear (h : Window f g φ s u a b) : b = -3*s*u := by
  have hl := h.recurrence.coeff (by decide : 0+1 < 8)
  rw [coeff_add,coeff_zero,spin_coeff,spin_coeff,spin_coeff,spin_zero,h.base,h.center] at hl
  norm_num at hl
  linear_combination hl/4

theorem Window.step (h : Window f g φ s u a b) (n : ℕ) (hn : n < 6) :
    ((n:K)+2)*((n-2)*s^2-a)*φ.coeff (n+2) +
      (3-n)*((-2-2*n)*s*u*φ.coeff (n+1)+(4-n)*u^2*φ.coeff n) = 0 := by
  have hl := h.recurrence.coeff (by omega : n+1+1 < 8)
  rw [coeff_add,coeff_zero,spin_coeff,spin_coeff,spin_coeff,spin_coeff,h.linear] at hl
  push_cast at hl
  linear_combination hl

theorem Window.diagonal (h : Window f g φ s u a b) :
    a = s^2 ∨ a = 2*s^2 ∨ a = 3*s^2 := by
  have h₅ := h.step 3 (by decide)
  have h₆ := h.step 4 (by decide)
  have h₇ := h.step 5 (by decide)
  norm_num at h₅ h₆ h₇
  by_cases hv : φ.coeff 5 = 0
  · right
    rw [hv] at h₆ h₇
    by_cases hw : φ.coeff 6 = 0
    · right
      rw [hw] at h₇
      apply mul_right_cancel₀ (h.gap hv hw)
      linear_combination -h₇/7
    left
    apply mul_right_cancel₀ hw
    linear_combination -h₆/6
  left
  exact (sub_eq_zero.mp (h₅.resolve_right hv)).symm

theorem Window.regular (h : Window f g φ s u a b) : s ≠ 0 := by
  rintro rfl
  have ha : a = 0 := by simpa using h.diagonal
  have hl := h.step 0 (by decide)
  have hn : u ≠ 0 := h.motion.resolve_left (not_not.mpr rfl)
  norm_num [ha,h.base,hn] at hl

def Relation (φ : K[X]) (x : K) (r : ℕ) : Prop := ∀ n : ℕ, n < 6 →
    ((n:K)+2)*(n+2-r)*φ.coeff (n+2) +
      (3-n)*((-2-2*n)*x*φ.coeff (n+1)+(4-n)*x^2*φ.coeff n) = 0

theorem Window.normal (h : Window f g φ s u a b) {r : ℕ} (ha : a = (r-4:K)*s^2) :
    Relation φ (u/s) r := by
  intro n hn
  have hl := h.step n hn
  rw [ha] at hl
  have hs := h.regular
  field_simp
  linear_combination hl

end J2.IntegralTwo
