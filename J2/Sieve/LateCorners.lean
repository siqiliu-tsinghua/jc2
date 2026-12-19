module

public import J2.Sieve.CornerCheck

/-! # Smaller kernel reductions for the final composite degrees -/

@[expose] public section
namespace J2.Sieve
namespace CornerOrder
variable {lo hi : ℕ} {cs : List Candidate}

theorem checkLate (h : Plan lo hi 0
    [14,19,22,25,27,29,31,33,35,37,39,40,42,43,44,45,46,47,48,49,50,51,52,53,54,
     55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,
     82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,102,104,106,109,112,116,
     120,124,128] cs) :
    cornerCases lo hi = cs :=
  (corner_blocks ..).trans h.eq

end CornerOrder

/-- Check each block separately, keeping one copy of the expected list. -/
scoped macro "verify_late_corners" : tactic => `(tactic|
  (apply CornerOrder.checkLate
   repeat
     apply CornerOrder.cutAt
     · decide
     rotate_left
   apply CornerOrder.last
   all_goals as_aux_lemma => decide +kernel))

end J2.Sieve
