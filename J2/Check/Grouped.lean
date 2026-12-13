module

public import J2.Check.Relation

/-! # Grouped evaluation of large linear combinations -/

@[expose] public section
namespace J2.Check

abbrev Groups := List (List Combo)

def foldSums : List Sum → Sum
  | [] => []
  | p::ps => add p (foldSums ps)

def grouped (ps : List Sum) (l : Groups) : Sum :=
  foldSums (l.map fun group => foldSums (group.map (combine ps)))

/-- The integer constant is added to the combination before division. -/
def nonzeroConst (db : Book) (n : ℕ) (ids : List ℕ) (a : ℤ) (l : Groups) : Bool :=
  a != 0 && multiple (reads db n) 8192 (add [(1,a)] (grouped (ids.map (reads db)) l))

variable {K : Type*} [Field K] {σ : ℕ → K} {ps : List Sum} {db : Book}
  {n : ℕ} {a : ℤ} {l : Groups} {ids : List ℕ}

theorem Zeroes.foldSums (h : Zeroes σ ps) : eval σ (Check.foldSums ps) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Check.foldSums,eval_add,h _ List.mem_cons_self,zero_add]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Zeroes.grouped (h : Zeroes σ ps) (l : Groups) : eval σ (Check.grouped ps l) = 0 := by
  apply Zeroes.foldSums
  intro p hp
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  apply Zeroes.foldSums
  intro q hq
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
  exact h.combine c

theorem Holds.end_grouped [CharZero K] (h : Holds σ db)
    (he : nonzeroConst db n ids a l = true) : False := by
  have hz : Zeroes σ (ids.map (Check.reads db)) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact h.reads i
  rw [nonzeroConst,Bool.and_eq_true,bne_iff_ne] at he
  have hu := eval_multiple (h.reads n) he.2
  rw [eval_add,hz.grouped,eval,eval,value_one,mul_one,add_zero,add_zero] at hu
  exact Int.cast_ne_zero.mpr he.1 hu

end J2.Check
