module

public import J2.Check.LaneRows
public import J2.Check.Lanes.ProductBlocks

/-! # Verifying the products of a packed quadratic row separately -/

@[expose] public section
namespace J2.Check.Lanes

def rowTerm (p x y : ℕ) (db : Book) (t : Pair) :=
  let f := mul (factor p x y db t.1) (factor p x y db t.2.1)
  scale 1 (.lit (t.2.2%(p:ℤ)).toNat) f

private theorem row_terms (p x y : ℕ) (db : Book) (r : Row) :
    row p x y db r = (r.map (rowTerm p x y db)).foldr merge [] := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨m,n,a⟩ := t
    rw [row, ih]
    rfl

theorem residual_of_terms {p x y : ℕ} {db : Book} {r : Row} {q : Check.Sum}
    (qs : List Expr) (a : r.map (rowTerm p x y db) = qs)
    (b : vanish p (merge (qs.foldr merge []) (gather p x y (times (1,-1) q))) = true) :
    residual p x y db r q = true := by
  rw [residual, row_terms, a, b]

end J2.Check.Lanes
