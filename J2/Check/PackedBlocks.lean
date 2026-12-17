module

public import J2.Check.PackedStage

/-! # Splitting the packed witnesses of a single elimination stage -/

@[expose] public section
namespace J2.Check.Packed

theorem batch_split {p H : ℕ} {ps : List Expr} {fs : Database} {cs : List Witness} (n : ℕ)
    (a : batch p H ps (fs.take n) (cs.take n) = true)
    (b : batch p H ps (fs.drop n) (cs.drop n) = true) : batch p H ps fs cs = true := by
  induction n generalizing fs cs with
  | zero => exact b
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      obtain ⟨x,r⟩ := f
      cases cs with
      | nil => contradiction
      | cons c cs =>
        rw [List.take_succ_cons,List.take_succ_cons,batch,Bool.and_eq_true] at a
        rw [batch,Bool.and_eq_true]
        exact ⟨a.1,ih a.2 b⟩

end J2.Check.Packed
