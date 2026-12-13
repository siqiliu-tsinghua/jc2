module

public import J2.Path.Descent
public import J2.Opposite.Populated

/-! # Joining the two ends and the horizontal row at the final step -/

@[expose] public section
namespace J2
namespace Sieve
open Opposite

/-- Reserve the chosen centre before partitioning the remaining degree. -/
def centredRows (A b t d : ℕ) : List (List ℕ) :=
  if b < t ∧ t ≤ A ∧ d ∣ t ∧ (t = A ∨ b ∣ A) then
    ((partitions d 1 (A/b-1) (A-t) (A-t)).map (insertOrder t)).filter (rowTest A b)
  else []

structure Track where
  candidate : Candidate
  height : ℕ
  route : Route
  horizontal : List ℕ
  deriving DecidableEq, Repr

def Track.marks (h : Track) :=
  Opposite.marks (h.candidate.g-h.height) h.height h.route.step 1

def Candidate.tracks (w : Candidate) : List Track :=
  w.heights.flatMap fun b =>
    (w.routes b).flatMap fun z =>
      let A := w.g-b
      let l := centredRows A b z.endpoint z.step
      if l.isEmpty || (Opposite.marks A b z.step 1).isEmpty then [] else
        l.map fun row => ⟨w,b,z,row⟩

def tracks (lo hi : ℕ) := (cornerCases lo hi).flatMap Candidate.tracks

def Track.sameRow (x y : Track) : Bool :=
  decide (x.candidate.g = y.candidate.g ∧ x.candidate.shape.r = y.candidate.shape.r ∧
    x.candidate.shape.s = y.candidate.shape.s ∧ x.height = y.height ∧ x.horizontal = y.horizontal)

def Track.closed (x : Track) (table : List Track) : Bool :=
  x.horizontal.all fun t => decide (t ≤ x.height) ||
    table.any fun y => x.sameRow y && decide (t = y.route.endpoint)

def closedTracks (lo hi : ℕ) : List Track :=
  let table := tracks lo hi
  table.filter fun x => x.closed table

variable {A b t d : ℕ} {l : List ℕ}

theorem centred_mem (ht : b < t) (hm : t ∈ l) (hs : l.Pairwise (· ≥ ·))
    (hn : l.sum = A) (hf : l.length ≤ A/b) (ho : ∀ i ∈ l, 0 < i ∧ d ∣ i)
    (hh : rowTest A b l = true) :
    l ∈ centredRows A b t d := by
  have he := (List.perm_cons_erase hm).sum_eq
  rw [List.sum_cons,hn] at he
  have hdiv : t = A ∨ b ∣ A := by
    have h₁ := (Bool.and_eq_true_iff.mp hh).1
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h₁
    rcases h₁ with hi|hi
    · have he' := List.length_erase_of_mem hm
      rw [List.eq_nil_of_length_eq_zero (show (l.erase t).length = 0 by omega),
        List.sum_nil,add_zero] at he
      exact .inl he.symm
    exact .inr hi.1
  rw [centredRows,ite_eq_left ⟨ht,by omega,(ho _ hm).2,hdiv⟩]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l.erase t,mem_partitions (List.Pairwise.erase t hs)
    (by omega) ?_ ?_ ?_,?_⟩,hh⟩
  · intro i hi
    simpa using ho _ (List.mem_of_mem_erase hi)
  · intro i hi
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) i hi
    omega
  · rw [List.length_erase_of_mem hm]; omega
  exact List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (insert_sorted t (List.Pairwise.erase t hs)) hs
    ((insert_perm _ _).trans (List.perm_cons_erase hm).symm)

end Sieve
end J2
