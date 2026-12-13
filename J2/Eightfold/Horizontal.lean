module

public import J2.OneEightyNine.Local
public import J2.Residue.Horizontal

/-! # Arbitrarily many horizontal centres of multiplicity 24 -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue OneEightyNine

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T H : Plane K} {z t : K} {A : ℕ} {B : Polynomial K}

theorem at_horizontal (h : Horizontal P Q T 2 3 A 9) (hr : Fraction P Q 18 B R)
    (ha : B*slice P 18 ≠ 0)
    (g : Branch (translateX t P) (translateX t Q) H z (A+9) 2 3 24 9 3 1 3 2 8) :
    slice R 17 ≠ 0 ∧ (B*slice P 18).rootMultiplicity t ≤
      (slice R 17).rootMultiplicity t + 3 := by
  have h₀ := h.translate t
  have ht := at_eight g (h₀.minimal.horizontal h₀.left) (hr.translate t)
  rw [slice_translateX,slice_translateX,← mul_comp] at ht
  obtain ⟨hn,hx⟩ := ht.bound (mt comp_X_add_C_eq_zero_iff.mp ha)
  have hu : slice R 17 ≠ 0 := fun e => hn (comp_X_add_C_eq_zero_iff.mpr e)
  rw [order_comp ha (by simp),order_comp hu (by simp),eval_add,eval_X,eval_C,zero_add] at hx
  exact ⟨hu,hx⟩

/-- Each heavy point can account for at most two degrees of the denominator
of the primitive, despite using at least 24 places on the horizontal row. -/
theorem nine (h : Horizontal P Q T 2 3 A 9) (hl : 12+A < 12*(A/9))
    (hc : ∀ t : K, 9 < (row T).rootMultiplicity t →
      24 ≤ (row T).rootMultiplicity t ∧
      ∃ H z, Branch (translateX t P) (translateX t Q) H z (A+9) 2 3 24 9 3 1 3 2 8) :
    False := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  obtain ⟨t,ht⟩ := h.heavy
  obtain ⟨_,H,z,g⟩ := hc t ht
  have hn := (at_horizontal h hr hd g).1
  obtain ⟨u,hu,he⟩ := h.large_pole hr ha hn (Nat.div_mul_le_self _ _) hl
  obtain ⟨ho,F,a,hg⟩ := hc u hu
  have hw := (at_horizontal h hr hd hg).2
  change 12*((slice R 17).rootMultiplicity u + 1) + (row T).rootMultiplicity u <
    12*((slice P (2*9))^n*slice P 18).rootMultiplicity u at he
  omega

end J2.Eightfold
