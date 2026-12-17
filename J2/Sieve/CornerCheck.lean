module

public import J2.Sieve.CornerOrder

/-! # Splitting the verification of a list of corners

The cut points determine the size of each kernel reduction. At a cut, the
left block is checked against the corresponding prefix of the claimed list.
The suffix is carried to the next step. Only the ordinary equality of lists
is exported by clients.
-/

@[expose] public section
namespace J2.Sieve
namespace CornerOrder

/-- The first coordinate ranges from `start` up to the end of the search.
The remaining cut points matter only for the sizes of the kernel checks. -/
structure Plan (lo hi start : ℕ) (cuts : List ℕ) (cs : List Candidate) : Prop where
  eq : block lo hi start (hi/3-3+1-start) = cs

variable {lo hi start cut : ℕ} {cuts : List ℕ} {cs : List Candidate}

theorem cutAt (h : start < cut ∧ cut < hi/3-3+1)
    (left : checkBlock lo hi start (cut-start) =
      cs.takeWhile fun x => decide (x.shape.edge.M < cut))
    (right : Plan lo hi cut cuts (cs.dropWhile fun x => decide (x.shape.edge.M < cut))) :
    Plan lo hi start (cut::cuts) cs := by
  constructor
  rw [show hi/3-3+1-start = (cut-start) + (hi/3-3+1-cut) by omega,
    block_add,show start+(cut-start) = cut by omega,right.eq,block_eq,left,
    List.takeWhile_append_dropWhile]

theorem last (h : checkBlock lo hi start (hi/3-3+1-start) = cs) :
    Plan lo hi start cuts cs :=
  ⟨(block_eq ..).trans h⟩

/-- Use shorter blocks near the expensive multiplicities in the searches
through 404. The first cut past the search range ends the splitting.
Changing the cut points cannot change the statement being verified. -/
theorem check (h : Plan lo hi 0
    [20,26,30,33,36,39,42,44,46,49,52,54,56,58,60,61,63,65,67,69,71,73,75,76,78,79,81,
     82,84,85,87,90,91,94,98,103,109,117,123,129] cs) :
    cornerCases lo hi = cs :=
  (corner_blocks ..).trans h.eq

end CornerOrder

/-- Check each block separately, keeping one copy of the expected list. -/
scoped macro "verify_corners" : tactic => `(tactic|
  (apply CornerOrder.check
   repeat
     apply CornerOrder.cutAt
     · decide
     rotate_left
   apply CornerOrder.last
   all_goals as_aux_lemma => decide +kernel))

end J2.Sieve
