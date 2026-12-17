module

public import J2.Check.Cascade

/-! # Splitting a sequential certificate without changing its row indices -/

@[expose] public section
namespace J2.Check

variable {p x : ℕ} {ps : List Sum} {cs : List Step}

private theorem cascade_append (l r : List Step) :
    cascade p x ps (l ++ r) = (cascade p x ps l && cascade p x (prepend l ps) r) := by
  induction l generalizing ps with
  | nil => simp [cascade,prepend]
  | cons step l ih =>
    obtain ⟨n,q,c⟩ := step
    simp only [List.cons_append,cascade,prepend,ih,Bool.and_assoc]

/-- The suffix can use exactly the rows available after the prefix. -/
theorem cascade_split (n : ℕ) (left : cascade p x ps (cs.take n) = true)
    (right : cascade p x (prepend (cs.take n) ps) (cs.drop n) = true) :
    cascade p x ps cs = true := by
  rw [← List.take_append_drop n cs,cascade_append,left,right]
  rfl

end J2.Check
