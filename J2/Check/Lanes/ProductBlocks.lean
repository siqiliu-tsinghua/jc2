module

public import J2.Check.Lanes.Bezout
public import Mathlib.Tactic.Eval

/-! # Checking packed products before combining them -/

@[expose] public section
namespace J2.Check.Lanes

-- Define these once. A downstream file can import several certificates.
deriving instance Lean.ToExpr, DecidableEq for Cell

def readProduct (u : Expr × Codes) := mul u.1 (loadBase 256 u.2)

theorem map_split {α β : Type} {l : List α} {f : α → β} {ps : List β} (n : ℕ)
    (a : (l.take n).map f = ps.take n)
    (b : (l.drop n).map f = ps.drop n) : l.map f = ps := by
  conv_lhs => rw [← List.take_append_drop n l, List.map_append, a, b, List.take_append_drop]

private theorem combination_products (fs : List Expr) (cs : List Codes) :
    combination fs cs = ((fs.zip cs).map readProduct).foldr merge [] := by
  induction fs generalizing cs with
  | nil => cases cs <;> rfl
  | cons f fs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [combination, ih]
      rfl

theorem bezout_of_products {p : ℕ} {fs : List Expr} {cs : List Codes} (qs : List Expr)
    (a : (fs.zip cs).map readProduct = qs)
    (b : vanish p (merge [(1,.lit 1)] (qs.foldr merge [])) = true) :
    bezout p fs cs = true := by
  rw [bezout, combination_products, a, b]

end J2.Check.Lanes
