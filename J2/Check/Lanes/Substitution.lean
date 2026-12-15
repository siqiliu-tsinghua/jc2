module

public import J2.Check.Lanes.Byte

/-! # Verified simultaneous substitutions in packed polynomial identities -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

abbrev Assignments := List (ℕ × Check.Sum)

def Assigned {K : Type*} [Field K] (σ : ℕ → K) (db : Assignments) : Prop :=
  ∀ t ∈ db, value σ t.1 = Check.eval σ t.2

/-- When fuel is exhausted the remaining factors stay in the monomial.
Thus an insufficient budget cannot create a spurious identity. -/
def expandMon (p x y : ℕ) (db : Assignments) : ℕ → ℕ → Expr
  | 0,m => collect x y 38 m (.lit 1)
  | n+1,m =>
    match db.find? (fun a => m%a.1 == 0) with
    | none => collect x y 38 m (.lit 1)
    | some a => mul (expandMon p x y db n (m/a.1)) (gather p x y a.2)

def expand (p x y : ℕ) (db : Assignments) (n : ℕ) : Check.Sum → Expr
  | [] => []
  | (m,b)::f =>
    merge (scale 1 (.lit (b%(p:ℤ)).toNat) (expandMon p x y db n m)) (expand p x y db n f)

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y n k m : ℕ}
    {db : Assignments} {f g : Check.Sum} {fs gs : List Check.Sum}

theorem Assigned.push (h : Assigned σ db) (he : value σ m = Check.eval σ f) :
    Assigned σ ((m,f)::db) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact he
  exact h t ht

theorem unexpanded (σ : ℕ → K) (x y m : ℕ) :
    Means σ (value σ x) (value σ y) (collect x y 38 m (.lit 1)) (value σ m) := by
  simpa using collect_ok (σ := σ) (Cell.lit_ok (value σ x) (value σ y) 1) 38 m

variable [CharP K p]

theorem Assigned.mon (h : Assigned σ db) (hp : 0 < p) (x y n m : ℕ) :
    Means σ (value σ x) (value σ y) (expandMon p x y db n m) (value σ m) := by
  induction n generalizing m with
  | zero => exact unexpanded σ x y m
  | succ n ih =>
    rw [expandMon]
    split
    · exact unexpanded σ x y m
    rename_i t ht
    have hd' := List.find?_some ht
    have hd : m % t.1 = 0 := eq_of_beq hd'
    have he := h t (List.mem_of_find?_eq_some ht)
    have hz := (ih (m/t.1)).prod (gather_ok σ hp x y t.2)
    rwa [← he,← value_mul,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)] at hz

theorem Assigned.expand (h : Assigned σ db) (hp : 0 < p) (x y n : ℕ) (f : Check.Sum) :
    Means σ (value σ x) (value σ y) (Lanes.expand p x y db n f) (Check.eval σ f) := by
  induction f with
  | nil => exact .nil
  | cons t f ih =>
    obtain ⟨m,b⟩ := t
    have ht := (h.mon hp x y n m).times (Cell.lit_ok _ _ (b%(p:ℤ)).toNat) 1
    rw [value_one,one_mul,Packed.char_cast hp] at ht
    exact ht.add ih

def agrees (p x y n : ℕ) (db : Assignments) (f g : Check.Sum) :=
  vanish p (merge (expand p x y db n f) (gather p x y (times (1,-1) g)))

theorem Assigned.agrees (h : Assigned σ db) (hp : 0 < p) (hq : p ≤ 256)
    (he : Lanes.agrees p x y n db f g = true) : Check.eval σ f = Check.eval σ g := by
  have ht := ((h.expand hp x y n f).add (gather_ok σ hp x y (times (1,-1) g))).zero_byte hq he
  simpa [eval_times,value_one,← sub_eq_add_neg,sub_eq_zero] using ht

/-- Solve a linear equation after substituting any earlier assignments. -/
theorem Assigned.solve (h : Assigned σ db) (hp : 0 < p) (hq : p ≤ 256)
    (hf : Check.eval σ f = 0) (hk : ¬p ∣ k)
    (he : Lanes.agrees p x y n db f (times (1,k) (add [(m,1)] (times (1,-1) g))) = true) :
    Assigned σ ((m,g)::db) := by
  have hh := (h.agrees hp hq he).symm.trans hf
  simp only [eval_times,eval_add,Check.eval,Int.cast_natCast,Int.cast_one,Int.cast_neg,
    value_one,mul_one,one_mul,add_zero,neg_one_mul,← sub_eq_add_neg] at hh
  exact h.push (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mt (CharP.cast_eq_zero_iff K p k).mp hk)))

def checks (p x y n : ℕ) (db : Assignments) : List Check.Sum → List Check.Sum → Bool
  | _, [] => true
  | [], _::_ => false
  | f::fs, g::gs => agrees p x y n db f g && checks p x y n db fs gs

theorem Assigned.zeros (h : Assigned σ db) (hp : 0 < p) (hq : p ≤ 256)
    (hf : Zeroes σ fs) (he : checks p x y n db fs gs = true) : Zeroes σ gs := by
  induction gs generalizing fs with
  | nil => exact empty σ
  | cons g gs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      rw [checks,Bool.and_eq_true] at he
      refine Zeroes.cons (ih (fs := fs) (fun q hq => hf q (List.mem_cons_of_mem _ hq)) he.2) ?_
      exact (h.agrees hp hq he.1).symm.trans (hf f List.mem_cons_self)

end J2.Check.Lanes
