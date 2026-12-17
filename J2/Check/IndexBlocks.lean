module

public import J2.Check.Index
public import J2.Check.ModularBlocks

/-! # Reusing checked integer rows in an indexed modular stage -/

@[expose] public section
namespace J2.Check

theorem indexedStage_of_rows {p : ℕ} {S : System} {db fs : Book} {l : Lines}
    {cs : List Combo} (ps : List Sum) (a : (Index.build 7 2 db).rows S l = ps)
    (b : modBatch p ps fs cs = true) : indexedStage p S db l fs cs = true := by
  rw [indexedStage,a,b]

theorem Index.rows_split {t : Index} {S : System} {l : Lines} {ps : List Sum} (n : ℕ)
    (a : t.rows S (l.take n) = ps.take n)
    (b : t.rows S (l.drop n) = ps.drop n) : t.rows S l = ps := by
  unfold Index.rows at *
  conv_lhs => rw [← List.take_append_drop n l,List.map_append,a,b,List.take_append_drop]

end J2.Check
