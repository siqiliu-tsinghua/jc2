module

public import J2.Check.Saturate

/-! # Blockwise checking of linear combinations on the sevenfold plate

Multipliers refer to a list of rows with the most recent equation first.
Groups balance the additions in each relatively dense combination. -/

@[expose] public section
namespace J2.TwentyFour396.Seven
open Check

abbrev Block := List (Check.Sum × Groups)

def verify (ps : List Check.Sum) : Block → Bool
  | [] => true
  | (q,c)::cs => modCancel 43 1 ps q c && verify (q::ps) cs

def extend (ps : List Check.Sum) : Block → List Check.Sum
  | [] => ps
  | (q,_)::cs => extend (q::ps) cs

theorem verify_ok {K : Type*} [Field K] [CharP K 43] {σ : ℕ → K} {ps : List Check.Sum}
    {cs : Block} (h : Zeroes σ ps) (he : verify ps cs = true) : Zeroes σ (extend ps cs) := by
  induction cs generalizing ps with
  | nil => exact h
  | cons t cs ih =>
    obtain ⟨q,c⟩ := t
    rw [verify,Bool.and_eq_true] at he
    exact ih (h.cancel (by rw [value_one]; exact one_ne_zero) he.1) he.2

end J2.TwentyFour396.Seven
