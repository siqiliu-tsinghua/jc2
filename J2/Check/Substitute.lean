module

public import J2.Check.Block

/-! # Exact triangular substitution in sparse polynomial equations -/

@[expose] public section
noncomputable section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K} {db : Book} {xs : List Sum}
    {m i d c : ℕ} {a b : ℤ} {p : Sum} {f : Fact}

/-- Substitute the known factors of a monomial once. The bound only
limits the amount of work, since the unused cofactor remains symbolic. -/
def substMonomial (db : Book) : ℕ → ℕ → Fraction
  | 0, x => (1, [(x,1)])
  | k+1, x =>
    match db.find? (fun u => 1 < u.1 && x % u.1 == 0) with
    | none => (1,[(x,1)])
    | some (y,q,s) => Fraction.prod (q,s) (substMonomial db k (x/y))

def substTerm (db : Book) (k d x : ℕ) (a : ℤ) : Sum :=
  let u := substMonomial db k x
  if d % u.1 == 0 then times (1,a*(d/u.1:ℕ)) u.2 else [(x,a*d)]

def substitute (db : Book) (k d : ℕ) : Sum → Sum
  | [] => []
  | (x,a)::p => add (substTerm db k d x a) (substitute db k d p)

theorem Holds.substMonomial (h : Holds σ db) (k x : ℕ) :
    eval σ (Check.substMonomial db k x).2 = ((Check.substMonomial db k x).1:K)*value σ x := by
  induction k generalizing x with
  | zero => simp [Check.substMonomial,eval]
  | succ k ih =>
    rw [Check.substMonomial]
    split
    · simp [eval]
    rename_i y q s he
    have hy := h _ (List.mem_of_find?_eq_some he)
    rw [eval_form,sub_eq_zero] at hy
    have hh := List.find?_some he
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    have hx : y ∣ x := Nat.dvd_of_mod_eq_zero hh.2
    simp only [Fraction.prod,eval_mul,hy,ih,Nat.cast_mul]
    rw [mul_mul_mul_comm,← value_mul,Nat.mul_div_cancel' hx]

theorem Holds.substTerm (h : Holds σ db) (k d x : ℕ) (a : ℤ) :
    eval σ (Check.substTerm db k d x a) = d*((a:K)*value σ x) := by
  simp only [Check.substTerm,beq_iff_eq]
  split
  · rename_i he
    rw [eval_times,h.substMonomial,value_one,Int.cast_mul,Int.cast_natCast]
    have he' := congrArg (Nat.cast (R := K)) (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he))
    rw [Nat.cast_mul] at he'
    linear_combination a*value σ x*he'
  · simp [eval];ring

theorem Holds.substitute (h : Holds σ db) (k d : ℕ) (p : Sum) :
    eval σ (Check.substitute db k d p) = d*eval σ p := by
  induction p with
  | nil => simp [Check.substitute,eval]
  | cons t p ih =>
    obtain ⟨x,a⟩ := t
    rw [Check.substitute,eval_add,h.substTerm,ih,eval,mul_add]

/-- On the next input equation, subtract a multiple of the claimed
relation and test the resulting identity after the earlier substitutions. -/
def matchesRow (db : Book) (p : Sum) (k d m : ℕ) (a b : ℤ) (f : Fact) : Bool :=
  0 < d && b != 0 &&
    (substitute db k d (add (times (1,a) p) (times (m,b) (form f)))).isEmpty

theorem Holds.matchesRow [CharZero K] (h : Holds σ db) (hp : eval σ p = 0)
    (hm : value σ m ≠ 0) (he : Check.matchesRow db p c d m a b f = true) :
    eval σ (form f) = 0 := by
  simp only [Check.matchesRow,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.isEmpty_iff] at he
  have hu := h.substitute c d (add (times (1,a) p) (times (m,b) (form f)))
  rw [he.2,eval,eval_add,eval_times,eval_times,hp,mul_zero,zero_add] at hu
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left
    (Nat.cast_ne_zero.mpr he.1.1.ne'))).resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr he.1.2) hm)

theorem Zeroes.row (h : Zeroes σ xs) (i : ℕ) : eval σ (xs[i]?.getD []) = 0 := by
  cases he : xs[i]? with
  | none => rfl
  | some s => exact h _ (List.mem_of_getElem? he)

theorem Holds.nextRow [CharZero K] (h : Holds σ db) (hp : Zeroes σ xs)
    (hm : value σ m ≠ 0) (he : Check.matchesRow db (xs[i]?.getD []) c d m a b f = true) :
    Holds σ (f::db) :=
  h.cons (h.matchesRow (hp.row i) hm he)

theorem Holds.nextZero [CharZero K] (h : Holds σ db) (hp : Zeroes σ xs)
    (he : Check.matchesRow db (xs[i]?.getD []) c d 1 a b (0,1,p) = true) :
    eval σ p = 0 :=
  h.matchesRow (hp.row i) (by rw [value_one]; exact one_ne_zero) he

end J2.Check
