module

public import J2.Check.Lanes.Linear

/-! # Residual equations, powers and vanishing parameters -/

@[expose] public section
namespace J2.Check.Lanes.Multiple
open Packed

variable {K : Type*} [Field K] {σ : ℕ → K} {p k x : ℕ} {c : Plan} {db bs : Database}

def residual (db : Database) : List Expr :=
  (db.filter fun t => t.1 == 0).map fun t => load t.2

theorem Known.residual (h : Known σ k db) : Zeros σ k (Multiple.residual db) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,he⟩ := List.mem_filter.mp ht
  have hh := load_ok σ k t.2
  rw [h t hm,beq_iff_eq.mp he,show value σ 0 = 0 by simp [value]] at hh
  exact hh

theorem Known.zero (h : Known σ k db) (he : (x,[]) ∈ db) : value σ x = 0 :=
  (h _ he).symm

theorem Known.power {n : ℕ} (h : Known σ k db) (he : (x^n,[]) ∈ db) : value σ x = 0 := by
  have ht := h.zero he
  rw [value_pow] at ht
  exact eq_zero_of_pow_eq_zero ht

theorem unpack_cons (σ : ℕ → K) (k j u : ℕ) (s : Codes) :
    eval σ (unpack k ((j,u)::s)) =
      value σ j * eval σ (digits k 32 u) + eval σ (unpack k s) := by
  rw [unpack,List.map_cons,foldSums,eval_add,eval_times,Int.cast_one,one_mul]
  rfl

def dead (xs : List ℕ) (r : Codes) :=
  r.all fun t => xs.any fun x => t.1%x == 0

def cleared (db : Database) (x : ℕ) := x == 0 || db.any fun t => t.1 == x && t.2.isEmpty

def erase (xs : List ℕ) (db : Database) :=
  db.map fun t => if dead xs t.2 then (t.1,[]) else t

variable {xs : List ℕ} {r : Codes}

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

theorem Known.erase (h : Known σ k db) (hs : ∀ i ∈ xs, value σ i = 0) :
    Known σ k (Multiple.erase xs db) := by
  intro q hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  split
  · rename_i he
    exact ((dead_ok k hs he).symm.trans (h _ ht))
  exact h _ ht

theorem Known.cleared (h : Known σ k db) (hc : Multiple.cleared db x = true) : value σ x = 0 := by
  simp only [Multiple.cleared,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,
    List.isEmpty_iff] at hc
  rcases hc with rfl|⟨⟨y,r⟩,ht,rfl,rfl⟩
  · simp [value]
  exact h.zero ht

end J2.Check.Lanes.Multiple
