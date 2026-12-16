module

public import J2.Check.Modular
public import J2.Check.Plug

/-! # Propagating modular consequences through a triangular system -/

@[expose] public section
noncomputable section
namespace J2.Check

/-- Put a newly proved substitution in front of the book and propagate it
    to all earlier right hand sides, including the residual equations. -/
def rewriteBook (p x : ℕ) (q : Sum) (db : Book) : Book :=
  (x,1,q) :: db.map fun f => (f.1,f.2.1,Descent.plug p x q f.2.2)

def powSum (q : Sum) : ℕ → Sum
  | 0 => [(1,1)]
  | n+1 => mul q (powSum q n)

def modConsequence (p : ℕ) (fs : List Sum) (q : Sum) (n : ℕ) (proof : Groups) :=
  modZero p (add (powSum q n) (grouped fs proof))

variable {K : Type*} [Field K] {σ : ℕ → K} {p n x : ℕ}
    {q r : Sum} {db nextDb : Book} {proof : Groups} {fs : List Sum}

theorem eval_powSum (σ : ℕ → K) (q : Sum) (n : ℕ) : eval σ (powSum q n) = eval σ q ^ n := by
  induction n with
  | zero => simp [powSum,eval,value_one]
  | succ n ih => rw [powSum,eval_mul,ih,pow_succ']

theorem solved_iff :
    eval σ (form (x,1,q)) = 0 ↔ value σ x = eval σ q := by
  rw [eval_form,Nat.cast_one,one_mul,sub_eq_zero,eq_comm]

variable [CharP K p]

theorem Holds.rewrite (h : Holds σ db) (he : value σ x = eval σ q) :
    Holds σ (rewriteBook p x q db) := by
  apply Holds.cons _ (solved_iff.mpr he)
  intro f hf
  obtain ⟨⟨y,d,b⟩,hb,rfl⟩ := List.mem_map.mp hf
  have ht := h _ hb
  rw [eval_form] at ht
  rw [eval_form,Descent.plug_eval he]
  exact ht

theorem Zeroes.modConsequence (h : Zeroes σ fs) (he : Check.modConsequence p fs q n proof = true) :
    eval σ q = 0 := by
  have ht := eval_modZero (σ := σ) he
  rw [eval_add,eval_powSum,h.grouped,add_zero] at ht
  exact eq_zero_of_pow_eq_zero ht

theorem Holds.propagate (h : Holds σ db)
    (he : modConsequence p (Check.residual db) (form (x,1,q)) n proof = true) :
    Holds σ (rewriteBook p x q db) :=
  h.rewrite (solved_iff.mp (h.residual.modConsequence he))

theorem Holds.split (h : Holds σ db)
    (he : modConsequence p (Check.residual db) (mul q r) n proof = true) :
    eval σ q = 0 ∨ eval σ r = 0 := by
  have ht := h.residual.modConsequence he
  rwa [eval_mul,mul_eq_zero] at ht

theorem Holds.splitAt (h : Holds σ db)
    (he : modConsequence p (Check.residual db) (mul (form (x,1,q)) (form (x,1,r))) n proof = true) :
    Holds σ (rewriteBook p x q db) ∨ Holds σ (rewriteBook p x r db) :=
  (h.split he).imp (fun e => h.rewrite (solved_iff.mp e)) (fun e => h.rewrite (solved_iff.mp e))

theorem Holds.contradiction (h : Holds σ db)
    (he : modConsequence p (Check.residual db) [(1,1)] n proof = true) : False := by
  simpa [eval,value_one] using h.residual.modConsequence he

omit [CharP K p] in
theorem Holds.same (h : Holds σ db) (he : (db == nextDb) = true) : Holds σ nextDb :=
  beq_iff_eq.mp he ▸ h

end J2.Check
