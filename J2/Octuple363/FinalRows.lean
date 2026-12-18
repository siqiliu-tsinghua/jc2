module

public import J2.Octuple363.Prune

/-! # The seven equations between normalized moments -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


def isUnit (d : ℕ) (A : Expr) (y : ℕ) (q : Codes) :=
  valid d (minus (mul A (term [(1,y)])) [(1,lit 1)]) q

def lowRow (D : Data) (n : ℕ) := slot D (10+n) (n+1) (n+3)
def highRow (D : Data) (n : ℕ) :=
  merge (slot D (10+n) (n+1) (n+2))
    (Check.Packed.scale 31 (lit 1) (slot D (10+n) n (n-1)))

def finalRow (D : Data) (i : ℕ) : Expr :=
  if i < 3 then lowRow D (i+1) else if i < 7 then highRow D (i-2) else []

variable [CharP K 59] {D : Data} {d y : ℕ}

theorem unit_ok (hd : root σ d = 0) (h : Holds σ A u) (ht : isUnit d A y q = true) :
    u ≠ 0 := by
  have hr := sub_eq_zero.mp (verified hd (minus_ok (h.mul (term_const σ y)) (atom σ 1)) ht)
  rw [value_one] at hr
  exact left_ne_zero_of_mul (hr.trans_ne one_ne_zero)

omit [CharP K 59] in
theorem final_ok (h : Scheme T) (hs : Products T D 14)
    (h₄ : T 14 3 0 ≠ 0) (h₁ : T 11 1 0 ≠ 0) : ∀ i, Holds (assign T) (finalRow D i) 0 := by
  rcases h.laws with he|he|⟨hu,hv⟩
  · exact (h₄ he).elim
  · exact (h₁ he).elim
  intro i
  unfold finalRow
  split
  · rw [← hu (i+1) (by omega) (by omega)]
    exact hs _ (by omega) _ _ (by omega)
  split
  · have ht := (hs (10+(i-2)) (by omega) (i-2+1) (i-2+2) (by omega)).merge
      ((hs (10+(i-2)) (by omega) (i-2) (i-2-1) (by omega)).scale 31 (word_one _))
    rw [mul_one,value_prime _ (by decide : Nat.Prime 31),
      show assign T 31 = T 15 1 3 from rfl,hv (i-2) (by omega) (by omega)] at ht
    exact ht
  exact rfl

end Verify

end J2.Octuple363
