module

public import J2.Check.Lanes.Terms

/-! # Substitution and row combinations over the parameter algebra -/

@[expose] public section
namespace J2.Check.Lanes.Multiple
open Packed

variable {K : Type*} [Field K] {σ : ℕ → K} {p k x : ℕ} {c : Plan} {db bs : Database}

def book (k : ℕ) (db : Database) : Book :=
  db.map fun r => (r.1,1,unpack k r.2)

def Known (σ : ℕ → K) (k : ℕ) (db : Database) :=
  ∀ r ∈ db, eval σ (unpack k r.2) = value σ r.1

def get (x : ℕ) : Database → Expr
  | [] => [(x,lit 1)]
  | (i,a)::d => if i == x then load a else get x d

def row (p : ℕ) (db : Database) : Row → Expr
  | [] => []
  | (i,j,a)::r => merge (scale 1 (lit (a%(p:ℤ)).toNat)
      (mul (get i db) (get j db))) (row p db r)

def Zeros (σ : ℕ → K) (k : ℕ) (rs : List Expr) :=
  ∀ r ∈ rs, Means σ (value σ k) r 0

abbrev Mix := List (ℕ × ℕ × ℕ)

def mix (rs : List Expr) : Mix → Expr
  | [] => []
  | (i,m,a)::l => merge (scale m (read 32 a) (rs[i]?.getD [])) (mix rs l)

theorem Known.of_book (h : Holds σ (book k db)) : Known σ k db := by
  intro r hr
  have hh := h (r.1,1,unpack k r.2) (List.mem_map_of_mem (f := fun q : ℕ × Codes =>
    (q.1,1,unpack k q.2)) hr)
  rwa [eval_form,Nat.cast_one,one_mul,sub_eq_zero] at hh

theorem Known.append (h : Known σ k db) (h' : Known σ k bs) : Known σ k (db++bs) :=
  fun r hr => (List.mem_append.mp hr).elim (h r) (h' r)

theorem Known.get (h : Known σ k db) (i : ℕ) :
    Means σ (value σ k) (Multiple.get i db) (value σ i) := by
  induction db with
  | nil => simpa only [Multiple.get,mul_one] using Means.single (σ := σ) (word_one (value σ k)) i
  | cons t db ih =>
    obtain ⟨j,a⟩ := t
    rw [Multiple.get]
    split
    · rename_i he
      rw [beq_iff_eq] at he
      subst j
      have hv : eval σ (unpack k a) = value σ i := h _ List.mem_cons_self
      rw [← hv]
      exact load_ok σ k a
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

variable {rs : List Expr}

theorem Zeros.mix (h : Zeros σ k rs) (l : Mix) :
    Means σ (value σ k) (Multiple.mix rs l) 0 := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    obtain ⟨i,m,a⟩ := t
    have he : Means σ (value σ k) (rs[i]?.getD []) 0 := by
      by_cases hi : i < rs.length
      · rw [List.getElem?_eq_getElem hi,Option.getD_some]
        exact h _ (List.getElem_mem hi)
      rw [List.getElem?_eq_none (by omega),Option.getD_none]
      exact .nil
    have ht := (he.times (read_ok σ k 32 a) m).add ih
    simpa only [Multiple.mix,mul_zero,add_zero] using ht

variable [CharP K p]

theorem char_cast (hp : 0 < p) (z : ℤ) :
    (((z%(p:ℤ)).toNat:ℕ):K) = (z:K) := by
  have hz := congrArg (fun t : ℤ => (t:K)) (Int.emod_add_mul_ediv z (p:ℤ))
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero K p,zero_mul,add_zero] at hz
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact hz


theorem Known.row (h : Known σ k db) (hp : 0 < p) (r : Row) :
    Means σ (value σ k) (Multiple.row p db r) (rowValue σ r) := by
  induction r with
  | nil => exact .nil
  | cons t r ih =>
    obtain ⟨i,j,a⟩ := t
    have ht := (((h.get i).prod (h.get j)).times
      (constant (value σ k) (a%(p:ℤ)).toNat) 1).add ih
    rw [value_one,one_mul,char_cast hp,← mul_assoc] at ht
    exact ht

theorem Known.rows {l : List Row} (h : Known σ k db) (hp : 0 < p)
    (hl : ∀ r ∈ l, rowValue σ r = 0) : Zeros σ k (l.map (Multiple.row p db)) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have hh := h.row hp r
  rwa [hl r hr] at hh

/-- A zero key means that the new expression itself vanishes. -/
def target (p : ℕ) (r : ℕ × Codes) : Expr :=
  if r.1 == 0 then load r.2 else merge (load r.2) [(r.1,lit (p-1))]

def solves (c : Plan) (p : ℕ) (rs : List Expr) (r : ℕ × Codes) (l : Mix) :=
  vanish c p (merge (target p r) (mix rs l))

def tests (c : Plan) (p : ℕ) (rs : List Expr) : Database → List Mix → Bool
  | [], _ => true
  | _, [] => false
  | r::t,l::ls => solves c p rs r l && tests c p rs t ls

theorem target_ok (σ : ℕ → K) (k : ℕ) (hp : 0 < p) (r : ℕ × Codes) :
    Means σ (value σ k) (target p r) (eval σ (unpack k r.2) - value σ r.1) := by
  rw [target]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    rw [he,show value σ 0 = 0 by simp [value],sub_zero]
    exact load_ok σ k _
  have he := (load_ok σ k r.2).add (Means.single (constant (value σ k) (p-1)) r.1)
  rw [Nat.cast_sub hp,CharP.cast_eq_zero K p,Nat.cast_one,zero_sub,mul_neg_one,← sub_eq_add_neg]
    at he
  exact he

theorem Zeros.solve {r : ℕ × Codes} {l : Mix} (h : Zeros σ k rs)
    (hc : Encodes (value σ k) c.modulus 0) (hp : 0 < p) (hs : p ≤ 256)
    (he : solves c p rs r l = true) : eval σ (unpack k r.2) = value σ r.1 := by
  have ht := ((target_ok σ k hp r).add (h.mix l)).zero hc hs he
  rwa [add_zero,sub_eq_zero] at ht

theorem Zeros.tests {ls : List Mix} (h : Zeros σ k rs)
    (hc : Encodes (value σ k) c.modulus 0) (hp : 0 < p) (hs : p ≤ 256)
    (he : Multiple.tests c p rs bs ls = true) : Known σ k bs := by
  induction bs generalizing ls with
  | nil => intro r hr; contradiction
  | cons r bs ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      rw [Multiple.tests,Bool.and_eq_true] at he
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact h.solve hc hp hs he.1
      exact ih he.2 t ht

end J2.Check.Lanes.Multiple
