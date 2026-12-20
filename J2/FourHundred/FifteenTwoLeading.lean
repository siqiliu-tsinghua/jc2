module

public import J2.FourHundred.FifteenTwoJet

/-! # The normalized pair and its common source -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo.Jet
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def sm (b : K) := term 6 (1:K)+term 1 b

def lg (b : K) := term 15 (1:K)+term 10 (5*b/2)+term 5 (15*b^2/8)+term 0 (5*b^3/16)

def lin (i : ℕ) (A B p q : K[X]) :=
  C (8-(i:K))*(p*derivative B)-C (20:K)*(derivative p*B)+
    (C (8:K)*(A*derivative q)-C (20-(i:K))*(derivative A*q))

theorem term_zero (i : ℕ) : term i (0:K) = 0 := by simp [term]

variable [CharZero K]

set_option maxHeartbeats 900000 in
theorem leading
    (h : C (8:K)*(sm b*derivative (term 15 1+term 10 a+term 5 c+term 0 d))-
      C (20:K)*(derivative (sm b)*(term 15 1+term 10 a+term 5 c+term 0 d)) = C J)
    (hj : J ≠ 0) :
    b ≠ 0 ∧ J = -25*b^4/4 ∧ term 15 1+term 10 a+term 5 c+term 0 d = lg b := by
  have e₁ := congrArg (fun f : K[X] => f.coeff 15) h
  have e₂ := congrArg (fun f : K[X] => f.coeff 10) h
  have e₃ := congrArg (fun f : K[X] => f.coeff 5) h
  have e₄ := congrArg (fun f : K[X] => f.coeff 0) h
  norm_num [sm,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff,coeff_C] at e₁ e₂ e₃ e₄
  have ha : a = 5*b/2 := by linear_combination -e₁/40
  subst a
  have hc : c = 15*b^2/8 := by linear_combination -e₂/80
  subst c
  have hd : d = 5*b^3/16 := by linear_combination -e₃/120
  subst d
  have he : J = -25*b^4/4 := by linear_combination -e₄
  exact ⟨fun hz => hj (by rw [he,hz];ring), he, rfl⟩

theorem Data.initial (h : Data P Q J) :
    ∃ b : K, b ≠ 0 ∧ J = -25*b^4/4 ∧ border P = sm b ∧ border Q = lg b := by
  have hp := h.small.row6_0
  have hq := h.large.row15_0
  rw [h.left] at hp
  rw [h.right] at hq
  have hh := congrArg border h.bracket
  rw [border_localJac,border_C,hp,hq] at hh
  have hw : C (8:K)*(border P*derivative (border Q))-
      C (20:K)*(derivative (border P)*border Q) = C J := by
    rw [hp,hq,map_ofNat,map_ofNat]
    push_cast at hh
    linear_combination hh
  rw [hp,hq] at hw
  obtain ⟨hb,he,hg⟩ := leading hw h.nz
  exact ⟨_,hb,he,hp,hq.trans hg⟩

end J2.FourHundred.FifteenTwo.Jet
