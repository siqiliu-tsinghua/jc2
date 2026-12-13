module

public import J2.Check.Block
public import J2.Check.Target

/-! # Sparse certificates valid over any field of the specified characteristic

The verifier expands integer rows. It only reduces the coefficients of the
final difference, so no primality or denominator oracle is needed.
-/

@[expose] public section
namespace J2.Check

def modZero (p : ℕ) (f : Sum) := f.all fun t => t.2 % (p:ℤ) == 0

def modProof (p : ℕ) (ps : List Sum) (f : Fact) (c : Combo) :=
  modZero p (add (times (1,-1) (form f)) (combine ps c))

def modBatch (p : ℕ) (ps : List Sum) : Book → List Combo → Bool
  | [], _ => true
  | _::_, [] => false
  | f::db, c::cs => modProof p ps f c && modBatch p ps db cs

def modStage (p : ℕ) (S : System) (db : Book) (l : Lines) (fresh : Book) (cs : List Combo) :=
  modBatch p (lines S db l) fresh cs

def modPower (p : ℕ) (ps : List Sum) (x k : ℕ) (g : Groups) :=
  modZero p (add [(x^k,1)] (grouped ps g))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x k : ℕ} {ps : List Sum} {q : Sum}
  {db fresh : Book} {f : Fact} {g : Groups} {c : Combo} {cs : List Combo}
  {S : System} {l : Lines}

theorem Zeroes.erase (h : Zeroes σ ps) (hx : value σ x = 0) :
    Zeroes σ (ps.map (remove x)) := by
  intro q hq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  rw [eval_remove hx,h _ hf]

variable [CharP K p]

theorem eval_modZero (h : modZero p q = true) : eval σ q = 0 := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m,a⟩ := t
    rw [modZero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨b,rfl⟩ := Int.dvd_of_emod_eq_zero h.1
    rw [eval,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero _ p,zero_mul,zero_mul,zero_add]
    exact ih h.2

theorem Zeroes.modProof (h : Zeroes σ ps) (he : Check.modProof p ps f c = true) :
    eval σ (form f) = 0 := by
  have hz := eval_modZero (σ := σ) he
  rw [eval_add,eval_times,h.combine,value_one] at hz
  simpa using hz

theorem Zeroes.modBatch (h : Zeroes σ ps) (he : Check.modBatch p ps fresh cs = true) :
    Holds σ fresh := by
  induction fresh generalizing cs with
  | nil => exact start _
  | cons f fresh ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Check.modBatch,Bool.and_eq_true] at he
      exact (ih he.2).cons (h.modProof he.1)

theorem Solution.modStage (h : Solution σ S) (hd : Holds σ db)
    (he : Check.modStage p S db l fresh cs = true) : Holds σ fresh :=
  (h.rows hd (l := l) rfl).modBatch he

theorem Zeroes.modPower (h : Zeroes σ ps)
    (he : Check.modPower p ps x k g = true) : value σ x = 0 := by
  have hz := eval_modZero (σ := σ) he
  rw [eval_add,h.grouped,eval,eval,value_pow] at hz
  exact eq_zero_of_pow_eq_zero (n := k) (by simpa using hz)

/-- Pull out the relations that no longer have a slot on their left side. -/
def residual (db : Book) : List Sum :=
  (db.filter (fun f => f.1 == 0)).map form

def clears (db : Book) (xs : List ℕ) (m : ℕ) : Bool :=
  m == 0 || let q := lookup m db
            q.1 == 1 && q.2.all fun t => xs.any fun x => t.1 % x == 0

omit [CharP K p] in
theorem Holds.residual (h : Holds σ db) : Zeroes σ (Check.residual db) := by
  intro q hq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  exact h _ (List.mem_filter.mp hf).1

omit [CharP K p] in
theorem Holds.clears {xs : List ℕ} (h : Holds σ db) (hz : ∀ i ∈ xs, value σ i = 0)
    (he : Check.clears db xs x = true) : value σ x = 0 := by
  simp only [Check.clears,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true] at he
  rcases he with rfl|⟨hd,ht⟩
  · simp [value]
  have hg := h.lookup x
  rw [hd,Nat.cast_one,one_mul] at hg
  rw [← hg]
  clear hg
  generalize (Check.lookup x db).2 = q at *
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m,a⟩ := t
    obtain ⟨i,hi,hm⟩ := ht _ List.mem_cons_self
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hm
    change m = i*j at hj
    rw [eval,hj,value_mul,hz i hi,zero_mul,mul_zero,zero_add]
    exact ih fun t h => ht _ (List.mem_cons_of_mem _ h)

end J2.Check
