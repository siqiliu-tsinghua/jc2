module

public import J2.Sieve.Blocks

/-! # Checking small corner allocations before the recursive grid search

This changes evaluation order only. The inexpensive rigid and divisibility
tests can fail before any recursion. When the distinguished multiplicity
leaves few possible parts, we can also run the corner tests on those parts
before descending the grid tree.
-/

@[expose] public section
namespace J2.Sieve.CornerOrder

/-- Check the position and degree before running the grid test on each part. -/
def corners (w : Edge) (r s : ℕ) :=
  (w.allocations.filter (w.cornerTest r s)).filter fun q => q.2.all (w.admits r s q.2)

/-- There is no other part, or the remaining weight is at most eight.
These cutoffs affect only which of two equivalent checks runs first. -/
def screen (w : Edge) (r s : ℕ) (q : Candidate) : Bool :=
  if (w.M-w.B)/w.D ≤ 1 ∨ w.c*(w.M/w.u-w.k) ≤ 8 then
    !(corners w r s).isEmpty && q.grid && !q.reverse.isEmpty
  else q.grid && !q.reverse.isEmpty && !q.corners.isEmpty

def checkEdge (lo hi : ℕ) (w : Edge) : List Candidate :=
  over (hi/(w.M+w.B)) fun s =>
    let g := hi/s
    if lo ≤ s*g ∧ w.M+w.B ≤ g then
      (List.range s).flatMap fun r =>
        if 1 < r ∧ Nat.Coprime r s ∧ (w.D ∣ w.c*g ∨ s ≤ hi-lo) ∧ w.rigidTest r s then
          (intervalAssign lo hi ⟨r,s,w⟩).filter fun q =>
            survives r s w.k w.D w.c w.k && screen w r s q
        else []
    else []

def checkBlock (lo hi start len : ℕ) : List Candidate :=
  let g := hi/3
  let es := (List.range' start len).flatMap fun M =>
    over (min (M-1) (g-M)) fun B =>
      if 3 ≤ B then over (M/2) fun u =>
        if u*B/M < u then withSlope M B u (u*B/M) else []
      else []
  es.flatMap (checkEdge lo hi)

variable {lo hi r s : ℕ} {w : Edge} {q : Candidate}

private theorem screen_eq (h : q.shape = ⟨r,s,w⟩) :
    screen w r s q = (q.grid && !q.reverse.isEmpty && !q.corners.isEmpty) := by
  have hc : corners w r s = q.corners := by
    simp only [Candidate.corners,h,corners,Edge.corners,Edge.positive,List.filter_filter,
      Bool.and_comm]
  unfold screen
  split
  · rw [hc]
    ac_rfl
  rfl

private theorem assigned (h : q ∈ intervalAssign lo hi ⟨r,s,w⟩) :
    q.shape = ⟨r,s,w⟩ ∧ (w.D ∣ w.c*(hi/s) ∨ s ≤ hi-lo) := by
  unfold intervalAssign at h
  split at h
  · unfold testHeight at h
    split at h
    · rename_i he
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,.inl he.2.2.1⟩
    contradiction
  rename_i hs
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp h
  split at hg
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl,.inr (le_of_not_gt hs)⟩
  contradiction

private theorem gate (l : List Candidate) (a : Prop) [Decidable a] (f : Candidate → Bool) :
    (if a then l.filter f else []) = l.filter (fun x => decide a && f x) := by
  by_cases ha : a <;> simp [ha]

private def keep (q : Candidate) :=
  !q.corners.isEmpty && (!q.reverse.isEmpty && (q.rigid && q.grid))

private theorem edge_eq (lo hi : ℕ) (w : Edge) :
    (intervalAt lo hi w).filter keep = checkEdge lo hi w := by
  unfold intervalAt checkEdge over
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro s _
  dsimp only
  split
  · rw [List.filter_flatMap]
    apply List.flatMap_congr
    intro r _
    rw [apply_ite (List.filter keep),List.filter_nil,gate,gate]
    apply List.filter_congr
    intro q h
    obtain ⟨hq,hd⟩ := assigned h
    rw [screen_eq hq]
    apply Bool.eq_iff_iff.mpr
    simp only [keep,Candidate.rigid,hq,Bool.and_eq_true,decide_eq_true_eq,hd,true_and]
    apply Iff.of_eq
    ac_rfl
  rfl

theorem block_eq (lo hi start len : ℕ) :
    block lo hi start len = checkBlock lo hi start len := by
  simp only [block,checkBlock,List.filter_filter,List.filter_flatMap]
  exact List.flatMap_congr fun w _ => edge_eq lo hi w

end J2.Sieve.CornerOrder
