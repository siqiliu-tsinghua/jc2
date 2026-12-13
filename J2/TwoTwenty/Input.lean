module

public import J2.TwoTen.Ten.Split
public import J2.Poles.ResidueCap
public import J2.Poles.OuterClock

/-! # The common ninth-order column for (165,220) and (110,275) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H R : Plane K} {z J : K} {r s : ℕ}

abbrev Input (r s : ℕ) (P Q R : Plane K) (z J : K) :=
  Data r s 5 4 10 6 P Q R (X^9*(X+C z)) J

theorem order (hz : z ≠ 0) : (X^9*(X+C z)).rootMultiplicity 0 = 9 := by
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 9 X_ne_zero) (monic_X_add_C z).ne_zero),
    order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
    rootMultiplicity_eq_zero (by simp [IsRoot,hz]),add_zero]

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem input (h : Branch P Q H z 55 r s 45 10 5 1 5 4 9) :
    ∃ (U V W : Plane K) (a J : K), a ≠ 0 ∧ Input r s U V W a J := by
  obtain ⟨U,V,W,F,J,g,hw,h₀,_⟩ := input_column h (γ := 6) rfl rfl
  have hn := pow_ne_zero 5 h.root_ne
  have he := two_roots (a := 1) (b := 9) g.monic hn g.degree (by have := h.col_zero; omega) hw
  have ht := g.translate (z^5)
  rw [he,pow_one,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at ht
  exact ⟨_,_,_,_,_,hn,ht⟩

theorem terminal (g : Input r s P Q R z J) (hz : z ≠ 0) (hrs : r+s = 7) :
    Tie P Q r s 9 1 2 := by
  have h := g.at_zero (order hz) (by decide)
  have hn : Sieve.children r s 5 4 9 (Sieve.survives r s 9) = false := by
    have := g.left
    have := g.right
    have hh : r = 2 ∧ s = 5 ∨ r = 3 ∧ s = 4 := by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨U,V,path,_,t⟩ := h.forced (a := 1) (b := 2) hn (by decide) (by rw [hrs])
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact t

end J2.TwoTwenty
