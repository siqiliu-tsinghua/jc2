module

public import J2.Check.Arithmetic
public import J2.Check.Derive

/-! # Checking a block of bilinear equations modulo earlier relations -/

@[expose] public section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K} {db db' : Book}
    {ps qs : List Sum} {S : System} {l : Lines} {g : Groups} {f : Fact} {a : ℤ}

theorem Zeroes.append (h : Zeroes σ ps) (h' : Zeroes σ qs) :
    Zeroes σ (ps++qs) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (h' q)

theorem Holds.append (h : Holds σ db) (h' : Holds σ db') :
    Holds σ (db++db') := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (h' q)

theorem Solution.rows (h : Solution σ S) (hd : Holds σ db)
    (he : lines S db l = ps) : Zeroes σ ps := by
  subst ps
  intro q hq
  obtain ⟨⟨i,j,d⟩,_,rfl⟩ := List.mem_map.mp hq
  rw [hd.expand,h i j,mul_zero]

def block (ps : List Sum) (f : Fact) (a : ℤ) (g : Groups) : Bool :=
  a != 0 && (add (times (1,-a) (form f)) (grouped ps g)).isEmpty

theorem Zeroes.block [CharZero K] (h : Zeroes σ ps) (he : Check.block ps f a g = true) :
    eval σ (form f) = 0 := by
  rw [Check.block,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at he
  have hz := congrArg (eval σ) he.2
  rw [eval_add,eval_times,h.grouped,add_zero,value_one,mul_one,Int.cast_neg,eval] at hz
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr he.1))

theorem Holds.cons (h : Holds σ db) (he : eval σ (form f) = 0) : Holds σ (f::db) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hh
  · exact he
  exact h q hh

end J2.Check
