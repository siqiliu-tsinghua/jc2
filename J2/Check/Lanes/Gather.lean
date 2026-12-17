module

public import J2.Check.Lanes.Power

/-! # Gathering packed monomials in a balanced tree

Each merge looks only at the two head labels. Among three nonempty
inputs both associations take the least head, adding the cells of all
ties. No sorting hypothesis is needed, even after stripping labels.
-/

@[expose] public section
namespace J2.Check.Lanes

private theorem plus_assoc (a b c : Cell) :
    (a.plus b).plus c = a.plus (b.plus c) := by
  simp [Cell.plus, Nat.add_assoc, max_assoc]

private theorem merge_nil (s : Expr) : merge s [] = s := by cases s <;> rfl

private theorem merge_left {i j : ℕ} {a b : Cell} {s t : Expr} (h : i < j) :
    merge ((i,a)::s) ((j,b)::t) = (i,a)::merge s ((j,b)::t) := by
  rw [merge,insertRow]
  simp only [h,ite_true]

private theorem merge_both {i : ℕ} {a b : Cell} {s t : Expr} :
    merge ((i,a)::s) ((i,b)::t) = (i,a.plus b)::merge s t := by
  rw [merge,insertRow]
  simp

private theorem merge_right {i j : ℕ} {a b : Cell} {s t : Expr} (h : j < i) :
    merge ((i,a)::s) ((j,b)::t) = (j,b)::merge ((i,a)::s) t := by
  rw [merge,insertRow]
  simp only [not_lt.mpr h.le,ite_false,beq_iff_eq,ne_of_gt h]

theorem merge_assoc (s t u : Expr) : merge (merge s t) u = merge s (merge t u) := by
  induction s generalizing t u with
  | nil => rfl
  | cons x s ih =>
    induction t generalizing u with
    | nil => rw [merge_nil]; rfl
    | cons y t jt =>
      induction u with
      | nil => rw [merge_nil,merge_nil]
      | cons z u ku =>
        obtain ⟨i,a⟩ := x
        obtain ⟨j,b⟩ := y
        obtain ⟨k,c⟩ := z
        rcases lt_trichotomy i j with h|h|h <;>
          rcases lt_trichotomy j k with g|g|g <;>
          rcases lt_trichotomy i k with f|f|f
        all_goals try omega
        all_goals
          subst_vars
          simp (disch := omega) only [merge_left, merge_both, merge_right, plus_assoc] at ku ⊢
          simp (disch := omega) only [ih, jt, ku, merge_left, merge_both, merge_right]

private theorem gather_append (p x y : ℕ) (s t : Check.Sum) :
    gather p x y (s ++ t) = merge (gather p x y s) (gather p x y t) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    obtain ⟨m,a⟩ := u
    rw [List.cons_append, gather, ih, gather, merge_assoc]

/-- Split long lists before inserting their terms. The depth affects cost only. -/
def gatherBalanced (p x y : ℕ) : ℕ → Check.Sum → Expr
  | 0, s => gather p x y s
  | n+1, s =>
    let k := s.length / 2
    merge (gatherBalanced p x y n (s.take k)) (gatherBalanced p x y n (s.drop k))

theorem gatherBalanced_eq (p x y n : ℕ) (s : Check.Sum) :
    gatherBalanced p x y n s = gather p x y s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [gatherBalanced]
    simp only [ih, ← gather_append, List.take_append_drop]

end J2.Check.Lanes
