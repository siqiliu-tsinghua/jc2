module

public import J2.Check.Saturate

/-! # Sequential modular linear combinations with cancellation

Each row follows from the already verified rows after multiplication by
a power of a designated nonzero monomial. New rows are indexed from the
front, so the dependencies of a step do not change when blocks are split.
-/

@[expose] public section
namespace J2.Check

abbrev Step := ℕ × Sum × Combo

def cascade (p x : ℕ) (ps : List Sum) : List Step → Bool
  | [] => true
  | (n,q,c)::cs =>
    modZero p (add (times (x^n,-1) q) (combine ps c)) && cascade p x (q::ps) cs

def prepend : List Step → List Sum → List Sum
  | [], ps => ps
  | (_,q,_)::cs, ps => prepend cs (q::ps)

variable {K : Type*} [Field K] {σ : ℕ → K} {p x : ℕ} {ps qs : List Sum} {cs : List Step}

theorem Zeroes.cascade [CharP K p] (h : Zeroes σ ps) (hx : value σ x ≠ 0)
    (he : Check.cascade p x ps cs = true) : Zeroes σ (prepend cs ps) := by
  induction cs generalizing ps with
  | nil => exact h
  | cons t cs ih =>
    obtain ⟨n,q,c⟩ := t
    rw [Check.cascade,Bool.and_eq_true] at he
    apply ih _ he.2
    apply h.cons
    have hh := eval_modZero (σ := σ) he.1
    rw [eval_add,eval_times,h.combine,add_zero,value_pow] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))

theorem Zeroes.take (h : Zeroes σ ps) (n : ℕ) : Zeroes σ (ps.take n) :=
  fun _ hq => h _ (List.mem_of_mem_take hq)

theorem Zeroes.toBook (h : Zeroes σ ps) {db : Book} (he : ps = db.map form) :
    Holds σ db := by
  subst ps
  exact fun _ hq => h _ (List.mem_map_of_mem hq)

end J2.Check
