module

public import J2.Check.Facts

/-! # Replaying a block of integer eliminations -/

@[expose] public section
namespace J2.Check

abbrev Cert := ℤ × Combo
abbrev Lines := List (ℕ × ℕ × ℕ)
abbrev System := ℕ → ℕ → Row

def verify (ps : List Sum) : Book → List Cert → Bool
  | [], _ => true
  | _::_, [] => false
  | f::db, (c,lin)::cs => checks ps f c lin && verify ps db cs

def lines (S : System) (db : Book) (l : Lines) : List Sum :=
  l.map fun (i,j,d) => expand db d (S i j)

def stage (S : System) (db : Book) (l : Lines) (fresh : Book) (cs : List Cert) : Bool :=
  verify (lines S db l) fresh cs

def remove (x : ℕ) (p : Sum) : Sum := p.filter (fun t => t.1 % x != 0)

def specialize (x : ℕ) (db : Book) : Book :=
  (x,1,[])::db.map (fun (y,d,p) => (y,d,remove x p))

def reduceTo (x : ℕ) (db : Book) (c : Cert) :=
  checks (db.map form) (x,1,[]) c.1 c.2

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K} {S : System}
  {ps : List Sum} {db fresh : Book} {cs : List Cert} {c : Cert} {l : Lines} {x : ℕ}

def Solution (σ : ℕ → K) (S : System) := ∀ i j, rowValue σ (S i j) = 0

theorem Zeroes.verify (h : Zeroes σ ps) (he : verify ps db cs = true) : Holds σ db := by
  induction db generalizing cs with
  | nil => simp [Holds]
  | cons f db ih =>
    cases cs with
    | nil => simp [Check.verify] at he
    | cons t cs =>
      obtain ⟨a,v⟩ := t
      rw [Check.verify,Bool.and_eq_true] at he
      intro g hg
      rcases List.mem_cons.mp hg with rfl|h'
      · exact h.check he.1
      · exact ih he.2 _ h'

omit [CharZero K] in
theorem start (σ : ℕ → K) : Holds σ [] := by simp [Holds]

theorem Solution.step (h : Solution σ S) (hd : Holds σ db)
    (he : stage S db l fresh cs = true) : Holds σ (fresh ++ db) := by
  have hz : Zeroes σ (lines S db l) := by
    intro p hp
    obtain ⟨⟨i,j,d⟩,_,rfl⟩ := List.mem_map.mp hp
    rw [hd.expand,h i j,mul_zero]
  intro f hf
  rcases List.mem_append.mp hf with h₁|h₂
  · exact hz.verify he f h₁
  · exact hd f h₂

theorem Holds.reduced (h : Holds σ db) (he : reduceTo x db c = true) :
    value σ x = 0 := by
  have hz : Zeroes σ (db.map form) := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    exact h f hf
  have hh := hz.check he
  simpa [eval_form,eval] using hh

omit [CharZero K] in
theorem eval_remove (hx : value σ x = 0) (p : Sum) : eval σ (remove x p) = eval σ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m,a⟩ := t
    rw [remove,List.filter_cons]
    simp only [bne_iff_ne]
    split
    · rw [eval,eval,← remove,ih]
    · rename_i he
      obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero (not_ne_iff.mp he)
      rw [← remove,ih,eval,value_mul,hx,zero_mul,mul_zero,zero_add]

theorem Holds.specialize (h : Holds σ db) (he : reduceTo x db c = true) :
    Holds σ (Check.specialize x db) := by
  have hx := h.reduced he
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hh
  · simp [eval_form,eval,hx]
  obtain ⟨⟨y,d,p⟩,hp,rfl⟩ := List.mem_map.mp hh
  have hv := h _ hp
  rw [eval_form] at hv
  rw [eval_form,eval_remove hx]
  exact hv

theorem Holds.finish (h : Holds σ db) (he : reduceTo 1 db c = true) : False :=
  one_ne_zero ((value_one σ).symm.trans (h.reduced he))

end J2.Check
