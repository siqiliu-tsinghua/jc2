module

public import J2.Triple364.Convolution

/-! # Six normalized equations on the first row -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

structure Angle (a b c p q r s : K) : Prop where
  h1 : -5*p + 7*a = 0
  h2 : -10*q + 2*a*p + 14*b = 0
  h3 : -15*r - 3*a*q + 9*b*p + 21*c = 0
  h4 : -20*s - 8*a*r + 4*b*q + 16*c*p = 0
  h5 : -13*a*s - 1*b*r + 11*c*q = 0
  h6 : -6*b*s + 6*c*r = 0
  last : c ≠ 0

theorem Frame.corner [CharZero K] (h : Frame P Q a₀ b₀ c₀ d₀ v₀) :
    Angle ((border P).coeff 4) ((border P).coeff 3) ((border P).coeff 2)
      ((border Q).coeff 6) ((border Q).coeff 5) ((border Q).coeff 4) ((border Q).coeff 3) := by
  have hf (i : ℕ) (hi : i < 2 ∨ 5 < i) : (border P).coeff i = 0 := by
    rw [← coeffX_zero,h.left.off (by omega)]
  have hg (i : ℕ) (hi : i < 3 ∨ 7 < i) : (border Q).coeff i = 0 := by
    rw [← coeffX_zero,h.right.off (by omega)]
  have he : cross 10 14 (border P) (border Q) = C a₀*X^5 := by
    norm_num [cross]
    rw [h.angle]
    ring
  have e1 := congrArg (fun f => coeff f 11) he
  have e2 := congrArg (fun f => coeff f 10) he
  have e3 := congrArg (fun f => coeff f 9) he
  have e4 := congrArg (fun f => coeff f 8) he
  have e5 := congrArg (fun f => coeff f 7) he
  have e6 := congrArg (fun f => coeff f 6) he
  have e7 := congrArg (fun f => coeff f 5) he
  norm_num [cross_coeff,Finset.sum_range_succ,hf,hg,h.left.top,h.right.top,coeff_C_mul_X_pow]
    at e1 e2 e3 e4 e5 e6 e7
  constructor
  · linear_combination e1/2
  · linear_combination e2/2
  · linear_combination e3/2
  · linear_combination e4/2
  · linear_combination e5/2
  · linear_combination e6/2
  intro hz
  apply h.head
  rw [hz] at e7
  linear_combination -e7

theorem Angle.first [CharZero K] {a b c p q r s : K} (h : Angle a b c p q r s) : a ≠ 0 := by
  rintro rfl
  obtain ⟨h1,h2,h3,h4,h5,h6,hc⟩ := h
  have hp : p = 0 := by linear_combination -h1/5
  subst p
  have hq : q = 7*b/5 := by linear_combination -h2/10
  subst q
  have hr : r = 7*c/5 := by linear_combination -h3/15
  subst r
  have hb : b*c = 0 := by linear_combination h5/14
  have ht := (mul_eq_zero.mp hb).resolve_right hc
  subst b
  exact pow_ne_zero 2 hc (by linear_combination 5*h6/42)

end J2.Triple364
