module

public import J2.Check.Grouped

/-! # Forcing a monomial to vanish using a relation among constants -/

@[expose] public section
namespace J2.Check

def vanishes (db : Book) (n : ℕ) (ids : List ℕ) (m : ℕ) (a : ℤ) (l : Groups) : Bool :=
  a != 0 && multiple (reads db n) 8192 (add [(m,a)] (grouped (ids.map (reads db)) l))

variable {K : Type*} [Field K] {σ : ℕ → K} {db : Book}
  {m n k : ℕ} {a : ℤ} {l : Groups} {ids : List ℕ}

theorem value_pow (σ : ℕ → K) (m n : ℕ) : value σ (m^n) = value σ m^n := by
  induction n with
  | zero => simp [value_one]
  | succ n ih => rw [pow_succ,value_mul,ih,pow_succ]

theorem Holds.target [CharZero K] (h : Holds σ db)
    (he : vanishes db n ids m a l = true) : value σ m = 0 := by
  have hz : Zeroes σ (ids.map (Check.reads db)) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact h.reads i
  rw [vanishes,Bool.and_eq_true,bne_iff_ne] at he
  have hu := eval_multiple (h.reads n) he.2
  rw [eval_add,hz.grouped,eval,eval,add_zero,add_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Int.cast_ne_zero.mpr he.1)

theorem Holds.erase (h : Holds σ db) (hx : value σ m = 0) :
    Holds σ (Check.specialize m db) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hh
  · simp [eval_form,eval,hx]
  obtain ⟨⟨y,d,p⟩,hp,rfl⟩ := List.mem_map.mp hh
  have hv := h _ hp
  rw [eval_form] at hv
  rw [eval_form,eval_remove hx]
  exact hv

theorem Holds.power [CharZero K] (h : Holds σ db)
    (he : vanishes db n ids (m^k) a l = true) : Holds σ (Check.specialize m db) :=
  h.erase (eq_zero_of_pow_eq_zero (by rw [← value_pow]; exact h.target he : value σ m^k = 0))

end J2.Check
