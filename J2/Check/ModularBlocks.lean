module

public import J2.Check.Modular

/-! # Verifying a modular stage a few rows at a time

An explicit intermediate list lets the kernel release the substitutions
before checking the linear combinations. Both equalities are checked, so
the stage still uses the original system and database.
-/

@[expose] public section
namespace J2.Check

variable {p : ℕ} {S : System} {db fs : Book} {l : Lines} {ps : List Sum} {cs : List Combo}

theorem modStage_of_lines (qs : List Sum) (rows : lines S db l = qs)
    (combos : modBatch p qs fs cs = true) : modStage p S db l fs cs = true := by
  rw [modStage,rows,combos]

theorem lines_split (n : ℕ) (a : lines S db (l.take n) = ps.take n)
    (b : lines S db (l.drop n) = ps.drop n) : lines S db l = ps := by
  unfold lines at *
  conv_lhs => rw [← List.take_append_drop n l,List.map_append,a,b,List.take_append_drop]

theorem modBatch_split (n : ℕ) (a : modBatch p ps (fs.take n) (cs.take n) = true)
    (b : modBatch p ps (fs.drop n) (cs.drop n) = true) : modBatch p ps fs cs = true := by
  induction n generalizing fs cs with
  | zero => exact b
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        rw [List.take_succ_cons,List.take_succ_cons,modBatch,Bool.and_eq_true] at a
        rw [modBatch,Bool.and_eq_true]
        exact ⟨a.1,ih a.2 b⟩

end J2.Check
