module

public import J2.Check.Substitute

/-! # Checking substitutions in batches before adding them in order -/

@[expose] public section
namespace J2.Check

def substTerms (db : Book) (k d : ℕ) (p : Sum) : List Sum :=
  p.map fun t => substTerm db k d t.1 t.2

variable {db : Book} {k d : ℕ} {p : Sum} {qs : List Sum}

theorem substTerms_split (n : ℕ)
    (a : substTerms db k d (p.take n) = qs.take n)
    (b : substTerms db k d (p.drop n) = qs.drop n) : substTerms db k d p = qs := by
  unfold substTerms at *
  conv_lhs => rw [← List.take_append_drop n p, List.map_append, a, b, List.take_append_drop]

private theorem substitute_eq (db : Book) (k d : ℕ) (p : Sum) :
    substitute db k d p = (substTerms db k d p).foldr add [] := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨x,a⟩ := t
    rw [substitute, ih]
    rfl

theorem substitute_empty (ts : List Sum) (a : substTerms db k d p = ts)
    (b : (ts.foldr add []).isEmpty = true) : (substitute db k d p).isEmpty = true := by
  rw [substitute_eq, a, b]

end J2.Check
