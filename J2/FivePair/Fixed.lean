module

public import J2.FivePair.Move
public import J2.Thirteen.Amplitude

/-! # The two third-order readings survive straightening -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}


theorem first_remainder (h₅ : Value P Q 20 256 5 0)
    (h₆ : Value P (y K*Q) 20 256 6 v) (a c : K) :
    Value (move a P) (y K*move a (adjust P Q c)) 20 256 6 v := by
  have hx : Value P ((y K-MvPolynomial.C a*x K)*adjust P Q c) 20 256 6 v := by
    have hf := (h₆.add (h₅.pad (-a) 1)).remove
      ((y K-MvPolynomial.C a*x K)*(MvPolynomial.C c*x K^4))
    rw [mul_zero,add_zero] at hf
    convert hf using 1
    unfold adjust
    rw [map_neg]
    ring
  have ht := hx.shift (by decide) (by decide : 0 < 1) a
  simpa only [move,map_mul,map_sub,subst_y,subst_C,subst_x,shiftY,pow_one,
    add_sub_cancel_right] using ht

theorem second_remainder (h₅ : Value P Q 20 256 5 0)
    (h₉ : Value (P^2) (Q^2) 40 256 9 v) (a c : K) :
    Value ((move a P)^2) ((move a (adjust P Q c))^2) 40 256 9 v := by
  have hx : Value (P^2) ((adjust P Q c)^2) 40 256 9 v := by
    have hl := (h₅.enlarge h₅ (by decide) (by decide)).pad (-2*c) 4
    rw [← sq,mul_zero] at hl
    have hf := (h₉.add hl).remove (-(MvPolynomial.C c*x K^4)^2)
    rw [add_zero] at hf
    convert hf using 1
    unfold adjust
    rw [map_mul,map_neg,map_ofNat]
    ring
  have ht := hx.shift (by decide) (by decide : 0 < 1) a
  rwa [map_pow,map_pow] at ht

theorem BranchRows.fixed (h : BranchRows P Q L M H) (h₅ : L 1 = 0) (h₉ : H 1 = 0)
    (a c : K) :
    let U := side 20 (move a P)
    let V := side 25 (move a (adjust P Q c))
    AtIndex U (y K*V) 20 16 3 (M (y K)) ∧ AtIndex (U^2) (V^2) 40 16 3 0 := by
  have hp : Low 20 (move a P) := move_low h.first a
  have hq := move_low (adjust_low h.first h.second c) a
  have hv := h.five 1
  have hw := h.nine 1
  rw [one_mul,h₅] at hv
  rw [one_mul,h₉] at hw
  have hx := first_remainder hv (h.six (y K)) a c
  have hy := second_remainder hv hw a c
  constructor
  · simpa only [pow_one] using read_weight hp hq (p := 1) (i := 6) (j := 1) (k := 3)
      (v := M (y K)) (by simpa only [pow_one] using hx) (by decide) rfl (by decide)
  simpa only [pow_zero,one_mul] using read_weight hp hq (p := 2) (i := 9) (j := 0) (k := 3)
    (v := 0) (by simpa only [pow_zero,one_mul] using hy) (by decide) rfl (by decide)

end J2.FivePair
