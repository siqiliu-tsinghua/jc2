module

public import J2.Path.Crossing
public import J2.Sieve.Interval

/-! # Splitting the kernel check of the crossing sieve into consecutive intervals -/

@[expose] public section
namespace J2.Sieve

/-- Restrict the first coordinate of the crossing vertex to a consecutive
interval. The last filters need only the data of the current candidate. -/
def block (lo hi start len : ℕ) : List Candidate :=
  let g := hi/3
  let es := (List.range' start len).flatMap fun M =>
    over (min (M-1) (g-M)) fun B =>
      if 3 ≤ B then over (M/2) fun u =>
        if u*B/M < u then withSlope M B u (u*B/M) else []
      else []
  ((((es.flatMap (intervalAt lo hi)).filter Candidate.grid).filter Candidate.rigid).filter
    (fun w => !w.reverse.isEmpty)).filter fun w => !w.corners.isEmpty

theorem corner_blocks (lo hi : ℕ) :
    cornerCases lo hi = block lo hi 0 (hi/3-3+1) := by
  unfold cornerCases gdCases rigidCases gridCases
  rw [interval_eq]
  simp only [block,intervalCases,intervalEdges,over,List.range_eq_range']

theorem block_add (lo hi start m n : ℕ) :
    block lo hi start (m+n) = block lo hi start m ++ block lo hi (start+m) n := by
  simp only [block,← List.range'_append_1,List.flatMap_append,List.filter_append]

end J2.Sieve
