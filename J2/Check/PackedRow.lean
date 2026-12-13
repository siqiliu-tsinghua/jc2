module

public import J2.Check.PackedSum

/-! # Evaluating bilinear coefficient equations over a one-parameter algebra -/

@[expose] public section
namespace J2.Check.Packed

/-- A known factor suffices. The remaining multiplier is kept as a monomial. -/
def find (m : ℕ) : Database → Expr
  | [] => [(m,lit 1)]
  | (x,r)::db =>
    if x != 0 && m%x == 0 then scale (m/x) (lit 1) (load r) else find m db

def get (k m : ℕ) (db : Database) : Expr :=
  if m == k then [(1,indet)] else find m db

def expand (p k : ℕ) (db : Database) : Row → Expr
  | [] => []
  | (m,n,z)::r => merge
      (scale 1 (lit (z%(p:ℤ)).toNat) (mul (get k m db) (get k n db))) (expand p k db r)

variable {K : Type*} [Field K] {σ : ℕ → K} {k p : ℕ} {db : Database}

theorem Knows.find (h : Knows σ k db) (m : ℕ) : Means σ k (Packed.find m db) (value σ m) := by
  induction db with
  | nil =>
    rw [Packed.find]
    simpa using Means.atom m (word_one (value σ k))
  | cons t db ih =>
    obtain ⟨x,r⟩ := t
    rw [Packed.find]
    split
    · rename_i ht
      rw [Bool.and_eq_true,beq_iff_eq] at ht
      have hd := Nat.dvd_of_mod_eq_zero ht.2
      have hh := (load_ok σ k r).scale (m/x) (word_one _)
      have hv : eval σ (unpack k r) = value σ x := h _ List.mem_cons_self
      rw [hv,mul_one,← value_mul,Nat.div_mul_cancel hd] at hh
      exact hh
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem Knows.get (h : Knows σ k db) (m : ℕ) : Means σ k (Packed.get k m db) (value σ m) := by
  rw [Packed.get]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst m
    simpa [value_one] using Means.atom 1 (variable_word (value σ k))
  exact h.find m

theorem char_cast [CharP K p] (hp : 0 < p) (z : ℤ) :
    (((z%(p:ℤ)).toNat:ℕ):K) = (z:K) := by
  have hz := congrArg (fun t : ℤ => (t:K)) (Int.emod_add_mul_ediv z (p:ℤ))
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero K p,zero_mul,add_zero] at hz
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact hz

theorem Knows.expand [CharP K p] (h : Knows σ k db) (hp : 0 < p) (r : Row) :
    Means σ k (Packed.expand p k db r) (rowValue σ r) := by
  induction r with
  | nil => simp [rowValue,Packed.expand,Means]
  | cons t r ih =>
    obtain ⟨m,n,z⟩ := t
    have ht := (((h.get m).mul (h.get n)).scale 1
      (constant (value σ k) (z%(p:ℤ)).toNat)).merge ih
    rw [value_one,one_mul,char_cast hp,← mul_assoc] at ht
    simpa only [Packed.expand,rowValue,List.map_cons,List.sum_cons] using ht

abbrev Multipliers := List (ℕ × ℕ × ℕ)

def combine (ps : List Expr) : Multipliers → Expr
  | [] => []
  | (j,m,u)::l => merge (scale m (read 64 u) (ps[j]?.getD [])) (combine ps l)

def Relations (σ : ℕ → K) (k : ℕ) (ps : List Expr) :=
  ∀ r ∈ ps, Means σ k r 0

theorem Relations.combine {ps : List Expr} (h : Relations σ k ps) (l : Multipliers) :
    Means σ k (Packed.combine ps l) 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨j,m,u⟩ := t
    have hv : Means σ k (ps[j]?.getD []) 0 := by
      cases he : ps[j]? with
      | none => rfl
      | some r => exact h _ (List.mem_of_getElem? he)
    have ht := (hv.scale m (read_ok σ k 64 u)).merge ih
    rw [mul_zero,add_zero] at ht
    exact ht

def rows (p k : ℕ) (S : System) (db : Database) (l : List (ℕ × ℕ)) :=
  l.map fun t => expand p k db (S t.1 t.2)

theorem Knows.rows [CharP K p] {S : System} (h : Knows σ k db) (hp : 0 < p)
    (hs : Solution σ S) (l : List (ℕ × ℕ)) : Relations σ k (Packed.rows p k S db l) := by
  intro r hr
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hr
  have he := h.expand hp (S i j)
  rwa [hs i j] at he

end J2.Check.Packed
