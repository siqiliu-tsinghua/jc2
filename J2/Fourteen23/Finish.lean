module

public import J2.Fourteen23.Certificate

/-! # The fourteenfold branch is impossible for all three light profiles -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Check

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

open Elim in
omit [IsAlgClosed K] in
theorem Light.impossible (h : Light A B) : False := by
  obtain ⟨σ,hp,hn⟩ := Elim.encode h
  have hz := equations hp
  have he := congrArg (Check.eval σ) checked
  rw [Check.eval_add,eval_times,value_one,Check.eval_mul,hz.grouped,add_zero,Int.cast_neg,
    Int.cast_natCast,mul_one] at he
  have hc : (Elim.multiple : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have ht : Check.eval σ cube ≠ 0 := by
    rw [cube,Check.eval_mul,Check.eval_mul]
    exact mul_ne_zero hn (mul_ne_zero hn hn)
  exact mul_ne_zero (neg_ne_zero.mpr hc) (mul_ne_zero ht ht) he

theorem branch (h : Branch P Q H z 110 2 3 90 20 5 1 10 4 14) : False := by
  obtain ⟨_,_,_,_,_,g⟩ := centered h
  obtain ⟨_,_,_,s⟩ := g.quiet
  obtain ⟨_,_,hu⟩ := s.light
  exact hu.impossible

end J2.Fourteen23
