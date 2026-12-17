module

public import J2.Path.Registration

/-! # Testing the possible endpoints while constructing a horizontal row

Every heavy part in a closed row is the endpoint of a route at the same height.
Test this necessary condition before recursing on the rest of the partition.
The final closure check still requires an actual witness with the same row and
shape. The resulting list is equal to the original one, including its order.
-/

@[expose] public section
namespace J2.Sieve
namespace Endpoints
open Opposite

abbrev Index := List (ℕ × ℕ)

/-- An overestimate suffices. Neither the shape nor the horizontal row is needed here. -/
def index (cs : List Candidate) : Index :=
  cs.flatMap fun w => w.heights.flatMap fun b => (w.routes b).map fun z => (b,z.endpoint)

def allowed (es : Index) (b i : ℕ) := decide (i ≤ b) || es.contains (b,i)

def supported (es : Index) (t : Track) := t.horizontal.all (allowed es t.height)

def parts (ok : ℕ → Bool) (d : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | fuel+1, cap, n =>
    if n = 0 then [[]] else
      over (min cap n) fun i =>
        if 0 < i ∧ d ∣ i ∧ ok i then
          (parts ok d fuel i (n-i)).map (i :: ·)
        else []

/-- The pointwise part of `rowTest`, applied before extending a partition. -/
def pointOK (b i : ℕ) : Bool := decide (b < i) || (decide (i < b) && lowerOK i b)

def rows (es : Index) (A b t d : ℕ) : List (List ℕ) :=
  if b < t ∧ t ≤ A ∧ d ∣ t ∧ (t = A ∨ b ∣ A) ∧ (allowed es b t && pointOK b t) then
    let ok := fun i => allowed es b i && pointOK b i
    ((parts ok d (A/b-1) (A-t) (A-t)).map (insertOrder t)).filter (rowTest A b)
  else []

def generate (es : Index) (w : Candidate) : List Track :=
  w.heights.flatMap fun b =>
    (w.routes b).flatMap fun z =>
      let A := w.g-b
      let l := rows es A b z.endpoint z.step
      if l.isEmpty || (Opposite.marks A b z.step 1).isEmpty then [] else
        l.map fun row => ⟨w,b,z,row⟩

def candidates (cs : List Candidate) := cs.flatMap (generate (index cs))

def close (cs : List Candidate) :=
  let table := candidates cs
  table.filter fun t => t.closed table

variable {es : Index} {cs : List Candidate} {x y : Track}

private theorem parts_eq (ok : ℕ → Bool) (d fuel cap n : ℕ) :
    parts ok d fuel cap n = (partitions d 1 fuel cap n).filter (·.all ok) := by
  induction fuel generalizing cap n with
  | zero =>
    rw [parts,partitions]
    split <;> rfl
  | succ fuel ih =>
    rw [parts,partitions]
    by_cases hn : n = 0
    · rw [ite_eq_left hn,ite_eq_left hn]; rfl
    simp only [ite_eq_right hn,over,List.filter_flatMap,one_mul]
    apply List.flatMap_congr
    intro i _
    by_cases hi : 0 < i ∧ d ∣ i
    · by_cases ho : ok i = true
      · simp [hi.1,hi.2,ho,ih,List.filter_map,Function.comp_def]
      simp [hi.1,hi.2,ho,List.filter_map,Function.comp_def]
    simp [hi,← and_assoc]

private theorem all_insert (ok : ℕ → Bool) (i : ℕ) (l : List ℕ) :
    (insertOrder i l).all ok = (ok i && l.all ok) := by
  rw [← List.all_cons]
  exact Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,(insert_perm i l).mem_iff])

private theorem rows_eq (es : Index) (A b t d : ℕ) :
    rows es A b t d = (centredRows A b t d).filter (·.all (allowed es b)) := by
  let ok := fun i => allowed es b i && pointOK b i
  have same : (centredRows A b t d).filter (·.all ok) =
      (centredRows A b t d).filter (·.all (allowed es b)) := by
    apply List.filter_congr
    intro l hl
    have h : rowTest A b l := by
      unfold centredRows at hl
      split at hl
      · exact (List.mem_filter.mp hl).2
      contradiction
    have hh : l.all (pointOK b) = true := (Bool.and_eq_true_iff.mp h).2
    have hall := List.all_eq_true.mp hh
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,ok,Bool.and_eq_true]
    exact ⟨fun h i hi => (h i hi).1,fun h i hi => ⟨h i hi,hall i hi⟩⟩
  rw [← same]
  unfold rows centredRows
  by_cases h : b < t ∧ t ≤ A ∧ d ∣ t ∧ (t = A ∨ b ∣ A)
  · rw [ite_eq_left h]
    have hf (l : List (List ℕ)) :
        (l.filter (rowTest A b)).filter (·.all ok) =
          (l.filter (·.all ok)).filter (rowTest A b) := by
      simp only [List.filter_filter,Bool.and_comm]
    conv_rhs => rw [hf,List.filter_map]
    dsimp only [ok]
    by_cases ht : (allowed es b t && pointOK b t) = true
    · rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,ht⟩]
      simp only [parts_eq,Function.comp_def,all_insert,ht,Bool.true_and]
    rw [ite_eq_right (fun he => ht he.2.2.2.2)]
    simp only [Function.comp_def,all_insert,Bool.eq_false_iff.mpr ht,Bool.false_and]
    simp
  rw [ite_eq_right h]
  split
  · rename_i ht
    exact (h ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩).elim
  rfl

private theorem generate_eq (es : Index) (w : Candidate) :
    generate es w = w.tracks.filter (supported es) := by
  simp only [generate,Candidate.tracks,List.filter_flatMap]
  apply List.flatMap_congr
  intro b _
  apply List.flatMap_congr
  intro z _
  rw [rows_eq]
  generalize centredRows (w.g-b) b z.endpoint z.step = l
  by_cases hm : (Opposite.marks (w.g-b) b z.step 1).isEmpty = true
  · simp [hm]
  cases l with
  | nil => simp
  | cons a l =>
    simp only [Bool.or_eq_true,hm,or_false,List.isEmpty_cons,Bool.false_eq_true,ite_false,
      List.filter_map,supported,Function.comp_def]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he]
      rfl
    rfl

theorem candidates_eq (cs : List Candidate) :
    candidates cs = (cs.flatMap Candidate.tracks).filter (supported (index cs)) := by
  rw [candidates,List.filter_flatMap]
  exact List.flatMap_congr fun w _ => generate_eq _ w

private theorem mem_index (h : x ∈ cs.flatMap Candidate.tracks) :
    (x.height,x.route.endpoint) ∈ index cs := by
  obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
  dsimp only at hx
  split at hx
  · contradiction
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨w,hw,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨z,hz,rfl⟩⟩⟩

private theorem support_of_closed (h : x.closed (cs.flatMap Candidate.tracks)) :
    supported (index cs) x := by
  apply List.all_eq_true.mpr
  intro i hi
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h i hi) with hl | he
  · exact Bool.or_eq_true_iff.mpr (.inl hl)
  obtain ⟨y,hy,he⟩ := List.any_eq_true.mp he
  simp only [Track.sameRow,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [allowed,he.1.2.2.2.1,he.2]
  simp [mem_index hy]

private theorem same_support (h : x.sameRow y) :
    supported es x = supported es y := by
  simp only [Track.sameRow,decide_eq_true_eq] at h
  rw [supported,supported,h.2.2.2.1,h.2.2.2.2]

private theorem closed_iff :
    x.closed (cs.flatMap Candidate.tracks) = true ↔
      x.closed (candidates cs) = true ∧ supported (index cs) x = true := by
  rw [candidates_eq]
  constructor
  · intro h
    have hs := support_of_closed h
    refine ⟨List.all_eq_true.mpr ?_,hs⟩
    intro i hi
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h i hi) with hl | he
    · exact Bool.or_eq_true_iff.mpr (.inl hl)
    obtain ⟨y,hy,he⟩ := List.any_eq_true.mp he
    have hs' := (same_support (es := index cs) (Bool.and_eq_true_iff.mp he).1).symm.trans hs
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,hs'⟩,he⟩))
  rintro ⟨h,_⟩
  apply List.all_eq_true.mpr
  intro i hi
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h i hi) with hl | he
  · exact Bool.or_eq_true_iff.mpr (.inl hl)
  obtain ⟨y,hy,he⟩ := List.any_eq_true.mp he
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨y,(List.mem_filter.mp hy).1,he⟩))

theorem closedTracks_eq (lo hi : ℕ) :
    closedTracks lo hi = close (cornerCases lo hi) := by
  unfold closedTracks tracks close
  dsimp only
  conv_rhs => rhs; rw [candidates_eq]
  rw [List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr
    (closed_iff.trans Bool.and_eq_true_iff.symm)

end Endpoints
end J2.Sieve
