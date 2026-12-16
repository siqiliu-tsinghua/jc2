module

public import J2.FiveEight.Correction
public import J2.Path.Apply

/-! # A common critical point excludes the quintuple corner of ratio five to eight -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

variable [CharZero K]

namespace Mother
variable (h : Mother P Q R f J z)
include h

theorem balance (h₁ : EvenBelow (reflect 10 (axisRow P 10)) d)
    (h₂ : EvenBelow (reflect 16 (axisRow Q 16)) d) (hd : d%2 = 1) (hu : d ≤ 15) :
    5*(reflect 16 (axisRow Q 16)).coeff d*(reflect 10 (axisRow P 10)).coeff 0 =
      8*(reflect 10 (axisRow P 10)).coeff d*(reflect 16 (axisRow Q 16)).coeff 0 := by
  let a := reflect 10 (axisRow P 10)
  let b := reflect 16 (axisRow Q 16)
  have hc := h.contact h₁ h₂ (.inr hd) hu
  have h₀ := h.contact (d := 0) (h₁.lower (by omega)) (h₂.lower (by omega)) (.inl rfl) (by decide)
  rw [pow_base,pow_base] at h₀
  apply mul_right_cancel₀ (pow_ne_zero 5 (base_ne h.right_degree (by decide)))
  linear_combination -a.coeff 0*(h₂.power hd 5) + b.coeff 0*(h₁.power hd 8) -
    a.coeff 0*b.coeff 0*hc + 8*a.coeff d*b.coeff 0*h₀

variable [IsAlgClosed K]

/-- The four residues eliminate consecutive odd terms after a translation.
No higher odd term can start in degree ten, so the other component also
has vanishing linear term. -/
theorem impossible (h9 : (axisRow P 10).coeff 9 = 0) : False := by
  let a := reflect 10 (axisRow P 10)
  let b := reflect 16 (axisRow Q 16)
  have ha : a.coeff 0 ≠ 0 := base_ne h.left_degree (by decide)
  have hb : b.coeff 0 ≠ 0 := base_ne h.right_degree (by decide)
  obtain ⟨t₃,t₅,t₇,t₉⟩ := h.four
  have both (d : ℕ) (hu : d ≤ 15) (hd : d%2 = 1) : a.coeff d = 0 ∧ b.coeff d = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have h₁ : EvenBelow a d := fun i hi ho => (ih i hi (by omega) ho).1
      have h₂ : EvenBelow b d := fun i hi ho => (ih i hi (by omega) ho).2
      have ht : 5*b.coeff d*a.coeff 0 = 8*a.coeff d*b.coeff 0 := h.balance h₁ h₂ hd hu
      have hf {p q : ℕ} (t : Test p q (axisRow P 10) (axisRow Q 16)) (hp : 0 < p)
          (he : q*16+1 = p*10+d) (hn : 5*p ≠ 8*q) : a.coeff d = 0 := by
        have hg : q*b.coeff d*a.coeff 0 = p*a.coeff d*b.coeff 0 :=
          t.balance h.left_degree h.right_degree hp hd he h₁ h₂
        have hn' : (5:K)*p-8*q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
        apply mul_left_cancel₀ hn'
        apply mul_right_cancel₀ hb
        linear_combination q*ht-5*hg
      have ha' : a.coeff d = 0 := by
        rcases (show d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ 10 < d by omega) with
          rfl|rfl|rfl|rfl|rfl|hi
        · simpa only [a,coeff_reflect,revAt_le (by decide : 1 ≤ 10)] using h9
        · exact hf t₃ (by decide) rfl (by decide)
        · exact hf t₅ (by decide) rfl (by decide)
        · exact hf t₇ (by decide) rfl (by decide)
        · exact hf t₉ (by decide) rfl (by decide)
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_reflect_le (by rw [h.left_degree]; exact hi))
      refine ⟨ha',?_⟩
      rw [ha',mul_zero,zero_mul] at ht
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right ha)).resolve_left (by norm_num)
  apply h.regular
  · simpa only [a,coeff_reflect,revAt_le (by decide : 9 ≤ 10)] using (both 9 (by decide) rfl).1
  · simpa only [b,coeff_reflect,revAt_le (by decide : 15 ≤ 16)] using (both 15 (by decide) rfl).2

end Mother

variable [IsAlgClosed K]

theorem exclude (g : Routed P Q H z 5 8 35 7 35 7 7 1 14 6 5 ⟨35,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := input g.toBranch
  obtain ⟨_,_,_,t,h9⟩ := h.normalized
  exact t.impossible h9

end J2.FiveEight
