module

public import J2.Sieve.Heights

/-! # An equivalent interval sieve with the slope denominator determined by division -/

@[expose] public section
namespace J2.Sieve

private theorem flatMap_at {α : Type} {n j : ℕ} {f : ℕ → List α}
    (h : ∀ i < n, j ≠ i → f i = []) :
    (List.range n).flatMap f = if j < n then f j else [] := by
  split
  next hj =>
    obtain ⟨l,r,hl⟩ := List.append_of_mem (List.mem_range.mpr hj)
    have hd := List.nodup_range (n := n)
    rw [hl,List.nodup_append,List.nodup_cons] at hd
    have h₁ : l.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun i hi =>
      h _ (List.mem_range.mp (by rw [hl]; simp [hi]))
        (hd.2.2 _ hi _ (by simp)).symm
    have h₂ : r.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun i hi =>
      h _ (List.mem_range.mp (by rw [hl]; simp [hi])) fun e => hd.2.1.1 (e ▸ hi)
    rw [hl,List.flatMap_append,List.flatMap_cons,h₁,h₂,List.nil_append,List.append_nil]
  next hj =>
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    have := List.mem_range.mp hi
    exact h _ this (by omega)

/-- The slope denominator is forced since the positive weight divides `M-B`. -/
theorem slope_unique {M B u : ℕ} (hb : 3 ≤ B) (hm : B < M) :
    (List.range u).flatMap (withSlope M B u) =
      if u*B/M < u then withSlope M B u (u*B/M) else [] := by
  apply flatMap_at
  intro v hv h
  unfold withSlope
  dsimp only
  split
  next hc =>
    have hl := hc.1
    have hd := Nat.le_of_dvd (by omega : 0 < M-B) hc.2.2.1
    exact (h (Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega))).elim
  rfl

def intervalEdges (g : ℕ) : List Edge :=
  over (g-3) fun M => over (min (M-1) (g-M)) fun B =>
    if 3 ≤ B then over (M/2) fun u =>
      if u*B/M < u then withSlope M B u (u*B/M) else []
    else []

theorem edges_eq (g : ℕ) : edges g = intervalEdges g := by
  unfold edges intervalEdges over
  refine List.flatMap_congr fun M _ => List.flatMap_congr fun B hb => ?_
  unfold withCorner over
  split
  next h =>
    have := List.mem_range.mp hb
    exact List.flatMap_congr fun u _ => slope_unique h (by omega)
  rfl

def testHeight (lo g : ℕ) (w : Case) : List Candidate :=
  if lo ≤ w.s*g ∧ w.edge.M+w.edge.B ≤ g ∧ w.edge.D ∣ w.edge.c*g ∧
      someUpTo g (fun b => heightTest g b w.edge) then [⟨g,w⟩] else []

def intervalAssign (lo hi : ℕ) (w : Case) : List Candidate :=
  if hi-lo < w.s then testHeight lo (hi/w.s) w else assign lo hi w

/-- A window narrower than the multiplier `s` contains at most one multiple. -/
theorem assign_eq (lo hi : ℕ) (w : Case) : assign lo hi w = intervalAssign lo hi w := by
  unfold intervalAssign
  split
  next hs =>
    change (List.range (hi/w.s+1)).flatMap (fun g => testHeight lo g w) = _
    rw [flatMap_at (j := hi/w.s), ite_eq_left (by omega)]
    intro g hg hn
    have hg' : g+1 ≤ hi/w.s := by omega
    have he := (Nat.le_div_iff_mul_le (by omega : 0 < w.s)).mp hg'
    rw [add_mul,one_mul,mul_comm g] at he
    unfold testHeight
    exact ite_eq_right fun h => by have := h.1; omega
  rfl

def intervalAt (lo hi : ℕ) (w : Edge) : List Candidate :=
  over (hi/(w.M+w.B)) fun s =>
    let g := hi/s
    if lo ≤ s*g ∧ w.M+w.B ≤ g then
      (List.range s).flatMap fun r =>
        if 1 < r ∧ Nat.Coprime r s ∧ survives r s w.k w.D w.c w.k = true then
          intervalAssign lo hi ⟨r,s,w⟩
        else []
    else []

theorem atEdge_eq (lo hi : ℕ) (w : Edge) :
    (atEdge hi w).flatMap (assign lo hi) = intervalAt lo hi w := by
  unfold atEdge intervalAt over
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro s _
  rw [List.flatMap_assoc]
  dsimp only
  split
  next =>
    apply List.flatMap_congr
    intro r _
    split
    · simp only [List.flatMap_singleton,assign_eq]
    rfl
  next h =>
    apply List.flatMap_eq_nil_iff.mpr
    intro r _
    split
    · rw [List.flatMap_singleton]
      apply List.flatMap_eq_nil_iff.mpr
      intro g hg
      have ht := Nat.le_of_lt_succ (List.mem_range.mp hg)
      dsimp only at ht ⊢
      exact ite_eq_right fun e => h ⟨e.1.trans (Nat.mul_le_mul_left _ ht),e.2.1.trans ht⟩
    rfl

def intervalCases (lo hi : ℕ) : List Candidate :=
  (intervalEdges (hi/3)).flatMap (intervalAt lo hi)

theorem interval_eq (lo hi : ℕ) : casesBetween lo hi = intervalCases lo hi := by
  unfold casesBetween search intervalCases
  rw [edges_eq,List.flatMap_assoc]
  exact List.flatMap_congr fun w _ => atEdge_eq _ _ w

end J2.Sieve
