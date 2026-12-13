module

public import J2.Check.Derive

/-!
# Exact linear combinations modulo a known polynomial relation

The first term of the relation is a nonzero constant. Each division step
subtracts an integer multiple of the relation. The checker needs neither a
normal form nor an irreducibility proof. Running out of fuel rejects the
certificate.
-/

@[expose] public section
namespace J2.Check

def cancel (b : ℤ) (q : Sum) : ℕ → Sum → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, (m,a)::p =>
    a % b == 0 && cancel b q n (add (times (m,-(a/b)) q) p)

def multiple (rule : Sum) (fuel : ℕ) (p : Sum) :=
  match rule with
  | (1,b)::q => b != 0 && cancel b q fuel p
  | _ => p.isEmpty

def reads (db : Book) (i : ℕ) : Sum := ((db[i]?).map form).getD []

def congruent (rule : Sum) (ps : List Sum) (f : Fact) (z : Cert) : Bool :=
  z.1 != 0 && multiple rule 4096 (add (times (1,-z.1) (form f)) (combine ps z.2))

def batch (rule : Sum) (ps : List Sum) : Book → List Cert → Bool
  | [], _ => true
  | _::_, [] => false
  | f::db, c::cs => congruent rule ps f c && batch rule ps db cs

def extension (S : System) (db : Book) (i : ℕ) (l : Lines) (fresh : Book) (cs : List Cert) : Bool :=
  batch (reads db i) (lines S db l) fresh cs

variable {K : Type*} [Field K] {σ : ℕ → K} {q p : Sum} {b : ℤ} {n : ℕ}
  {db fresh : Book} {c : Cert} {cs : List Cert} {ps : List Sum} {f : Fact}
  {S : System} {l : Lines}

theorem eval_cancel (h : eval σ q = -(b:K)) (he : cancel b q n p = true) : eval σ p = 0 := by
  induction n generalizing p with
  | zero => cases p <;> simp_all only [eval,cancel,Bool.false_eq_true]
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t p =>
      obtain ⟨m,a⟩ := t
      rw [cancel,Bool.and_eq_true,beq_iff_eq] at he
      have hx := ih he.2
      rw [eval_add,eval_times,h,Int.cast_neg] at hx
      have hd := congrArg (Int.cast (R := K)) (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero he.1))
      rw [Int.cast_mul] at hd
      rw [eval]
      linear_combination hx-value σ m*hd

theorem eval_multiple (h : eval σ q = 0) (he : multiple q n p = true) : eval σ p = 0 := by
  unfold multiple at he
  split at he
  · rw [eval,value_one,mul_one,add_eq_zero_iff_eq_neg] at h
    rw [Bool.and_eq_true] at he
    exact eval_cancel (by rw [h,neg_neg]) he.2
  · rw [List.isEmpty_iff] at he
    rw [he,eval]

theorem Holds.reads (h : Holds σ db) (i : ℕ) : eval σ (Check.reads db i) = 0 := by
  unfold Check.reads
  rcases he : db[i]? with _|p
  · rfl
  · exact h p (List.mem_of_getElem? he)

variable [CharZero K]

theorem Zeroes.congruent (h : Zeroes σ ps) (hq : eval σ q = 0)
    (he : Check.congruent q ps f c = true) : eval σ (form f) = 0 := by
  rw [Check.congruent,Bool.and_eq_true,bne_iff_ne] at he
  have hx := eval_multiple hq he.2
  rw [eval_add,eval_times,h.combine,add_zero,value_one,mul_one,Int.cast_neg] at hx
  exact (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr he.1))

theorem Zeroes.batch (h : Zeroes σ ps) (hq : eval σ q = 0)
    (he : Check.batch q ps fresh cs = true) : Holds σ fresh := by
  induction fresh generalizing cs with
  | nil => simp [Holds]
  | cons f db ih =>
    cases cs with
    | nil => simp [Check.batch] at he
    | cons t cs =>
      rw [Check.batch,Bool.and_eq_true] at he
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hh
      · exact h.congruent hq he.1
      exact ih he.2 _ hh

theorem Solution.extend (h : Solution σ S) (hd : Holds σ db)
    (he : extension S db n l fresh cs = true) : Holds σ (fresh ++ db) := by
  have hz : Zeroes σ (lines S db l) := by
    intro p hp
    obtain ⟨⟨i,j,d⟩,_,rfl⟩ := List.mem_map.mp hp
    rw [hd.expand,h i j,mul_zero]
  intro f hf
  rcases List.mem_append.mp hf with h₁|h₂
  · exact hz.batch (hd.reads n) he f h₁
  · exact hd f h₂

def linearEnd (db : Book) (n : ℕ) (ids : List ℕ) (z : Cert) : Bool :=
  congruent (reads db n) (ids.map (reads db)) (1,1,[]) z

theorem Holds.end_linear (hd : Holds σ db) {ids : List ℕ}
    (he : linearEnd db n ids c = true) : False := by
  have hz : Zeroes σ (ids.map (Check.reads db)) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hd.reads i
  have hu := hz.congruent (hd.reads n) (f := (1,1,[])) he
  simp [eval_form,eval,value_one] at hu

end J2.Check
