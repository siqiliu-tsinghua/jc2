module

public import J2.FiveRows.Clear
public import J2.Check.Plug

/-! # Elimination after splitting three factored equations into signs -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Check

variable {K : Type*} [Field K] {σ : ℕ → K} {p t k x : ℕ}
    {fs hs core : List Check.Sum} {db : Book} {qs : List Combo}
    {A B : Check.Sum} {c : Combo} {g : Groups} {xs ys : List ℕ}

def link (db : Book) (x : ℕ) := form (x,lookup x db)

theorem known (h : Holds σ db) (x : ℕ) : Check.eval σ (link db x) = 0 := by
  unfold link
  rw [eval_form,h.lookup,sub_self]

def replaceAll (p : ℕ) : Book → List Check.Sum → List Check.Sum
  | [],fs => fs
  | (x,d,q)::bs,fs =>
    let next := if d = 1 then fs.map (Descent.plug p x q) else fs
    replaceAll p bs next

theorem replace_ok [CharP K p] (h : Holds σ db) (hh : Zeroes σ fs) :
    Zeroes σ (replaceAll p db fs) := by
  induction db generalizing fs with
  | nil => exact hh
  | cons r db ih =>
    obtain ⟨i,d,q⟩ := r
    rw [replaceAll]
    apply ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    split
    · subst d
      have ht := h _ List.mem_cons_self
      rw [eval_form,Nat.cast_one,one_mul,sub_eq_zero] at ht
      exact Descent.next hh ht.symm _
    exact hh

theorem two_signs [CharP K p] (h : Zeroes σ fs)
    (ht : modProof p fs (0,1,Check.mul A B) c = true) :
    Check.eval σ A = 0 ∨ Check.eval σ B = 0 := by
  have he := h.modProof ht
  change Check.eval σ (Check.mul A B) = 0 at he
  rwa [eval_mul,mul_eq_zero] at he

def covers (db : Book) (xs ys : List ℕ) :=
  ys.all (clears db xs)

theorem covers_ok (h : Holds σ db) (hz : ∀ i ∈ xs, value σ i = 0)
    (he : covers db xs ys = true) : ∀ i ∈ ys, value σ i = 0 :=
  fun _ hi => h.clears hz (List.all_eq_true.mp he _ hi)

def branchTest (p t k : ℕ) (fs hs core : List Check.Sum) (db : Book)
    (qs : List Combo) (g : Groups) :=
  let rs := replaceAll p db fs
  modBatch p hs db qs && modPower p rs t k g && (rs.map (remove t) == core)

theorem branch_ok [CharP K p] (h : Zeroes σ fs) (h' : Zeroes σ hs)
    (he : branchTest p t k fs hs core db qs g = true) :
    Holds σ db ∧ value σ t = 0 ∧ Zeroes σ core := by
  simp only [branchTest,Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨⟨hc,hp⟩,rfl⟩ := he
  have hd := h'.modBatch hc
  have hr := replace_ok (p := p) hd h
  have ht := hr.modPower hp
  exact ⟨hd,ht,hr.erase ht⟩

def discard (xs : List ℕ) (fs : List Check.Sum) :=
  xs.foldl (fun qs x => qs.map (remove x)) fs

theorem discard_ok (h : Zeroes σ fs) (hz : ∀ i ∈ xs, value σ i = 0) :
    Zeroes σ (discard xs fs) := by
  induction xs generalizing fs with
  | nil => exact h
  | cons x xs ih =>
    exact ih (h.erase (hz _ List.mem_cons_self))
      (fun i hi => hz i (List.mem_cons_of_mem _ hi))

end J2.FiveRows
