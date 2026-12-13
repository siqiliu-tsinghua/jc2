module

public import J2.Check.PackedStage

/-! # Propagation of vanishing coordinates in packed tables -/

@[expose] public section
namespace J2.Check.Packed

def dead (xs : List ℕ) (r : Codes) :=
  r.all fun t => xs.any fun x => t.1%x == 0

def cleared (db : Database) (x : ℕ) := x == 0 || db.any fun t => t.1 == x && t.2.isEmpty

def erase (xs : List ℕ) (db : Database) :=
  db.map fun t => if dead xs t.2 then (t.1,[]) else t

variable {K : Type*} [Field K] {σ : ℕ → K} {k x : ℕ} {db : Database} {xs : List ℕ} {r : Codes}

theorem dead_ok (k : ℕ) (hs : ∀ i ∈ xs, value σ i = 0) (he : dead xs r = true) :
    eval σ (unpack k r) = 0 := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨j,v⟩ := t
    rw [dead,List.all_cons,Bool.and_eq_true,List.any_eq_true] at he
    obtain ⟨i,hi,ht⟩ := he.1
    obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ht)
    rw [unpack_cons,value_mul,hs i hi,zero_mul,zero_mul,ih he.2,add_zero]

theorem Knows.erase (h : Knows σ k db) (hs : ∀ i ∈ xs, value σ i = 0) :
    Knows σ k (Packed.erase xs db) := by
  intro q hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  split
  · rename_i he
    exact ((dead_ok k hs he).symm.trans (h _ ht))
  exact h _ ht

theorem Knows.cleared (h : Knows σ k db) (hc : Packed.cleared db x = true) : value σ x = 0 := by
  simp only [Packed.cleared,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,
    List.isEmpty_iff] at hc
  rcases hc with rfl|⟨⟨y,r⟩,ht,rfl,rfl⟩
  · simp [value]
  exact h.zero ht

end J2.Check.Packed
