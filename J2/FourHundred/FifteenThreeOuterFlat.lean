module

public import J2.FourHundred.FifteenThreeOuterGap

/-! # Translation at the third power removes the fourth row of the normalized pair -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree.Outer
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

variable [CharZero K]

theorem solve4 (hb : b ≠ 0)
    (h : lin 4 (sm b) (lg b) (term 0 a) (term 9 c+term 4 d) = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := congrArg (fun A : K[X] => A.coeff 14) h
  have h1 := congrArg (fun A : K[X] => A.coeff 9) h
  have h2 := congrArg (fun A : K[X] => A.coeff 4) h
  norm_num [lin,sm,lg,derivative_add,term_deriv,mul_add,add_mul,term_mul,term_scale,
    coeff_sub,coeff_add,term_coeff] at h0 h1 h2
  have hc : c = 0 := by linear_combination h0/15
  subst c
  have ha : a = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination b/100*h1 + 3/250*h2
  subst a
  exact ⟨rfl,rfl,by linear_combination -h1/30⟩

def gap (i : ℕ) := i = 1 ∨ i = 2 ∨ i = 4

theorem split_gap (j : ℕ) (hj : gap j ∨ j = 7) : SeparatedRow gap j := by
  unfold gap at *
  exact ⟨by omega,fun _ _ _ => by omega⟩

theorem Data.flats (h : Data P Q J) (h₅ : entry P 4 5 = 0) :
    ∀ j : ℕ, gap j ∨ j = 7 → coeffX P j = 0 ∧ coeffX Q j = 0 := by
  obtain ⟨b,hb,_,hp,hq⟩ := h.initial
  obtain ⟨u₁,v₁,u₂,v₂⟩ := flat h hb hp hq
  have h4 := bracket_row h (i:=4) (split_gap 4 (by simp [gap]))
    (by intro j hj he; rcases he with rfl|rfl|rfl; exact u₁; exact u₂; omega)
    (by intro j hj he; rcases he with rfl|rfl|rfl; exact v₁; exact v₂; omega)
  have u₄ := h.small.row6_4
  have v₄ := h.large.row10_4
  rw [h₅,term_zero,zero_add] at u₄
  rw [hp,hq,u₄,v₄] at h4
  obtain ⟨a₄,b₄,c₄⟩ := solve4 hb h4
  simp only [a₄,b₄,c₄,term_zero,add_zero] at u₄ v₄
  have hg (j : ℕ) (e : gap j) : coeffX P j = 0 ∧ coeffX Q j = 0 := by
    rcases e with rfl|rfl|rfl
    · exact ⟨u₁,v₁⟩
    · exact ⟨u₂,v₂⟩
    exact ⟨u₄,v₄⟩
  intro j hj
  rcases hj with e|rfl
  · exact hg _ e
  have h7 := bracket_row h (split_gap 7 (.inr rfl))
    (fun j _ e => (hg j e).1) (fun j _ e => (hg j e).2)
  have u₇ := h.small.row6_7
  have v₇ := h.large.row10_7
  rw [hp,hq,u₇,v₇] at h7
  obtain ⟨a₇,b₇,c₇⟩ := solve7 hb h7
  simp only [a₇,b₇,c₇,term_zero,add_zero] at u₇ v₇
  exact ⟨u₇,v₇⟩

end J2.FourHundred.FifteenThree.Outer
