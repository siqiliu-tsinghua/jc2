module

public import J2.Check.PackedRow

/-! # Checking elimination over a univariate relation

The multiplier of the relation is supplied along with each certificate.
The proof does not require a field structure on the quotient algebra.
-/

@[expose] public section
namespace J2.Check.Packed

abbrev Witness := Multipliers × Codes

def leftover (db : Database) : List Expr :=
  (db.filter fun t => t.1 == 0).map fun t => load t.2

def slot (x : ℕ) : Expr := if x == 0 then [] else [(x,lit 1)]

def proves (p H : ℕ) (ps : List Expr) (x : ℕ) (r : Codes) (c : Witness) :=
  vanish p (merge (slot x) (merge (scale 1 (lit (p-1)) (load r))
    (merge (combine ps c.1) (scale 1 (read 64 H) (load c.2)))))

def batch (p H : ℕ) (ps : List Expr) : Database → List Witness → Bool
  | [], _ => true
  | (_,_)::_, [] => false
  | (x,r)::fs, c::cs => proves p H ps x r c && batch p H ps fs cs

def stage (p k H : ℕ) (S : System) (db : Database) (l : List (ℕ × ℕ)) :=
  batch p H (rows p k S db l)

variable {K : Type*} [Field K] {σ : ℕ → K} {k p H x : ℕ} {db fresh : Database}
  {S : System} {l : List (ℕ × ℕ)} {ps : List Expr} {cs : List Witness} {r : Codes} {c : Witness}

theorem Knows.leftover (h : Knows σ k db) : Relations σ k (Packed.leftover db) := by
  intro r hr
  obtain ⟨⟨x,s⟩,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,he⟩ := List.mem_filter.mp ht
  have hx : x = 0 := beq_iff_eq.mp he
  have hh : eval σ (unpack k s) = value σ x := h _ hm
  have hs := load_ok σ k s
  rw [hh,hx,show value σ 0 = 0 by simp [value]] at hs
  exact hs

theorem slot_ok (σ : ℕ → K) (k x : ℕ) : Means σ k (slot x) (value σ x) := by
  rw [slot]
  split
  · rename_i he
    rw [beq_iff_eq] at he
    simp [he,value,Means]
  simpa using Means.atom x (word_one (value σ k))

theorem Knows.zero (h : Knows σ k db) (hx : (x,[]) ∈ db) : value σ x = 0 :=
  (h _ hx).symm

theorem Knows.power (h : Knows σ k db) {n : ℕ} (hx : (x^n,[]) ∈ db) : value σ x = 0 := by
  have hh := h.zero hx
  rw [value_pow] at hh
  exact eq_zero_of_pow_eq_zero hh

theorem Knows.single (h : value σ x = 0) : Knows σ k [(x,[])] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact h.symm

variable [CharP K p]

theorem Relations.proves (h : Relations σ k ps) (hp : 0 < p)
    (hH : eval σ (digits k 64 H) = 0) (hc : Packed.proves p H ps x r c = true) :
    eval σ (unpack k r) = value σ x := by
  have ht := (slot_ok σ k x).merge (((load_ok σ k r).scale 1 (constant _ (p-1))).merge
    ((h.combine c.1).merge ((load_ok σ k c.2).scale 1 (read_ok σ k 64 H))))
  have hh := ht.zero hc
  rw [hH,value_one,one_mul,one_mul,Nat.cast_sub hp,Nat.cast_one,CharP.cast_eq_zero K p,
    zero_sub,neg_mul,one_mul,zero_mul,zero_add,add_zero,← sub_eq_add_neg,sub_eq_zero] at hh
  exact hh.symm

theorem Relations.batch (h : Relations σ k ps) (hp : 0 < p)
    (hH : eval σ (digits k 64 H) = 0) (hc : Packed.batch p H ps fresh cs = true) :
    Knows σ k fresh := by
  induction fresh generalizing cs with
  | nil => simp [Knows]
  | cons t fs ih =>
    obtain ⟨x,r⟩ := t
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Packed.batch,Bool.and_eq_true] at hc
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h.proves hp hH hc.1
      exact ih hc.2 _ hq

theorem Knows.stage (h : Knows σ k db) (hp : 0 < p) (hH : eval σ (digits k 64 H) = 0)
    (hs : Solution σ S) (hc : Packed.stage p k H S db l fresh cs = true) :
    Knows σ k (fresh++db) :=
  ((h.rows hp hs l).batch hp hH hc).append h

end J2.Check.Packed
