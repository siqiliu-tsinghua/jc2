module

public import J2.Check.Lanes.Gather
public import J2.Check.Lanes.ProductBlocks
public import J2.Check.Lanes.Tagged

/-! # Preserving a weight interval while checking its summands in batches -/

@[expose] public section
namespace J2.Check.Lanes.Tagged

private theorem band_append (a b : ℕ) (s t : Blocks) :
    band a b (s ++ t) = merge (band a b s) (band a b t) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨i,f⟩ := x
    rw [List.cons_append, band, band, ih]
    split
    · rw [merge_assoc]
    · rfl

private theorem band_flatten (a b : ℕ) (parts : List Blocks) :
    band a b parts.flatten = (parts.map (band a b)).foldr merge [] := by
  induction parts with
  | nil => rfl
  | cons s ss ih => rw [List.flatten_cons, band_append, ih]; rfl

theorem vanish_of_parts {p a b : ℕ} {s : Blocks} {parts : List Blocks}
    (hs : s = parts.flatten) (qs : List Expr) (ht : parts.map (band a b) = qs)
    (hz : vanish p (qs.foldr merge []) = true) : vanish p (band a b s) = true := by
  rw [hs, band_flatten, ht, hz]

end J2.Check.Lanes.Tagged
