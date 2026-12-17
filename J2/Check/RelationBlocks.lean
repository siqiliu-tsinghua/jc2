module

public import J2.Check.Relation

/-! # Verifying a batch of exact congruences a few witnesses at a time -/

@[expose] public section
namespace J2.Check

theorem extension_of_lines {S : System} {db fs : Book} {i : ℕ} {l : Lines}
    {cs : List Cert} (ps : List Sum) (a : lines S db l = ps)
    (b : batch (reads db i) ps fs cs = true) : extension S db i l fs cs = true := by
  rw [extension,a,b]

theorem lines_split {S : System} {db : Book} {l : Lines} {ps : List Sum} (n : ℕ)
    (a : lines S db (l.take n) = ps.take n)
    (b : lines S db (l.drop n) = ps.drop n) : lines S db l = ps := by
  unfold lines at *
  conv_lhs => rw [← List.take_append_drop n l,List.map_append,a,b,List.take_append_drop]

theorem batch_split {q : Sum} {ps : List Sum} {fs : Book} {cs : List Cert} (n : ℕ)
    (a : batch q ps (fs.take n) (cs.take n) = true)
    (b : batch q ps (fs.drop n) (cs.drop n) = true) : batch q ps fs cs = true := by
  induction n generalizing fs cs with
  | zero => exact b
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        rw [List.take_succ_cons,List.take_succ_cons,batch,Bool.and_eq_true] at a
        rw [batch,Bool.and_eq_true]
        exact ⟨a.1,ih a.2 b⟩

end J2.Check
