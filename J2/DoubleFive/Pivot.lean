module

public import J2.DoubleFive.Assignment
public import J2.Check.Substitute

/-! # Reading individual pivots after clearing denominators -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive
open Check

namespace Code

variable {K : Type*} [Field K] {σ : ℕ → K}

def lightRow : Fact :=
  (tag 5 15 2,1,[(label 4,1),(tag 5 15 1,1),(D*tag 5 12 3,-1)])

theorem Exact.base (h : Exact σ) : Holds σ [lightRow] := by
  apply (start σ).cons
  rw [lightRow,eval_form]
  have he := h.light
  unfold Light at he
  simp only [eval,value_mul,Int.cast_one,Int.cast_neg,Nat.cast_one,he]
  ring

variable [CharZero K] {db : Book} {p : Check.Sum}

theorem pivot (hd : Holds σ db) (hp : eval σ p = 0)
    (d : ℕ) (a b : ℤ) (f : Fact) (he : matchesRow db p 12 d 1 a b f = true) :
    eval σ (form f) = 0 :=
  hd.matchesRow hp (by rw [value_one]; exact one_ne_zero) he

theorem project (hd : Holds σ db) (hp : eval σ p = 0)
    (d : ℕ) (a b : ℤ) (q : Check.Sum)
    (he : matchesRow db p 12 d 1 a b (0,1,q) = true) : eval σ q = 0 :=
  pivot hd hp d a b _ he

end Code

end J2.DoubleFive
