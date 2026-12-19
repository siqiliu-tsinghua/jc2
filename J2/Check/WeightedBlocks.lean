module

public import J2.Check.Weighted

/-! # Checking products in a single weighted row

Make the individual products available before folding the row. Their
coefficients and their order are verified against the original expansion.
-/

@[expose] public section
namespace J2.Check

def rowProducts (db : Book) (d : ℕ) (r : Row) :=
  r.map fun (x,y,a) => product d a (lookup x db) (lookup y db) x y

variable {db : Book} {d e m : ℕ} {r : Row} {ps : List Sum} {t : Sum}

theorem rowProducts_split (n : ℕ)
    (a : rowProducts db d (r.take n) = ps.take n)
    (b : rowProducts db d (r.drop n) = ps.drop n) : rowProducts db d r = ps := by
  unfold rowProducts at *
  conv_lhs => rw [← List.take_append_drop n r, List.map_append, a, b, List.take_append_drop]

private theorem expand_rowProducts (db : Book) (d : ℕ) (r : Row) :
    expand db d r = (rowProducts db d r).foldr add [] := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨x,y,a⟩ := a
    rw [expand, ih]
    rfl

theorem weighted_of_products (qs : List Sum) (a : rowProducts db d r = qs)
    (b : add (mul (expand db e [(m,1,1)]) (qs.foldr add [])) [] = t) :
    weighted db e d [(m,r)] = t := by
  rw [weighted, weighted, expand_rowProducts db d r, a, b]

theorem weighted_add_of_products {u : Sum} (qs : List Sum) (a : rowProducts db d r = qs)
    (b : add (add (mul (expand db e [(m,1,1)]) (qs.foldr add [])) []) u = t) :
    add (weighted db e d [(m,r)]) u = t := by
  rw [weighted, weighted, expand_rowProducts db d r, a, b]

end J2.Check
