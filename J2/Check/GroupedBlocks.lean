module

public import J2.Check.Target

/-! # Checking partial sums of a grouped certificate

Each prefix is folded into the sum of its suffix, preserving the exact order
of addition in `grouped`. An incorrect intermediate sum cannot satisfy the
corresponding equality.
-/

@[expose] public section
namespace J2.Check

def prependGroups (ps : List Sum) (t : Sum) : Groups → Sum
  | [] => t
  | g::gs => add (foldSums (g.map (combine ps))) (prependGroups ps t gs)

variable {ps : List Sum} {gs : Groups} {t u : Sum}

private theorem grouped_append (l r : Groups) :
    grouped ps (l ++ r) = prependGroups ps (grouped ps r) l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change add _ (grouped ps (l ++ r)) = add _ (prependGroups ps (grouped ps r) l)
    rw [ih]

theorem grouped_step {i : ℕ} (n : ℕ) (prev : grouped ps (gs.drop (i+n)) = t)
    (cur : prependGroups ps t ((gs.drop i).take n) = u) : grouped ps (gs.drop i) = u := by
  have h := grouped_append (ps := ps) ((gs.drop i).take n) ((gs.drop i).drop n)
  rwa [List.take_append_drop,List.drop_drop,prev,cur] at h

theorem vanishes_of_grouped {db : Book} {n m : ℕ} {ids : List ℕ} {a : ℤ}
    (s : Sum) (h : grouped (ids.map (reads db)) gs = s)
    (hc : (a != 0 && multiple (reads db n) 8192 (add [(m,a)] s)) = true) :
    vanishes db n ids m a gs = true := by
  rw [vanishes,h,hc]

end J2.Check
