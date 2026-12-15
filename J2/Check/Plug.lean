module

public import J2.Check.Modular

/-! # Substitution of a sparse polynomial for a solved monomial in finite characteristic -/

@[expose] public section
noncomputable section
namespace J2.Check.Descent

/-- Replace up to `n` copies of a known variable in one monomial. -/
def term (x : ℕ) (g : Sum) : ℕ → ℕ → ℤ → Sum
  | 0, m, b => [(m,b)]
  | n+1, m, b =>
    if m % x == 0 then mul g (term x g n (m/x) b) else [(m,b)]

def substitute (x : ℕ) (g : Sum) : Sum → Sum
  | [] => []
  | (m,b)::q => add (term x g 32 m b) (substitute x g q)

def trim (p : ℕ) : Sum → Sum
  | [] => []
  | (m,b)::q => emit m (b%(p:ℤ)) (trim p q)

def plug (p x : ℕ) (g q : Sum) : Sum :=
  if g.isEmpty then remove x q
  else if q.any fun t => t.1 % x == 0 then trim p (substitute x g q) else q

variable {K : Type*} [Field K] {σ : ℕ → K} {x : ℕ} {g : Sum}
    {fs : List Sum}

theorem term_eval (h : value σ x = eval σ g) (n m : ℕ) (b : ℤ) :
    eval σ (term x g n m b) = b*value σ m := by
  induction n generalizing m with
  | zero => simp [term,eval]
  | succ n ih =>
    rw [term]
    split
    · rename_i he
      have hm := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (eq_of_beq he))
      rw [eval_mul,ih,← h,mul_comm (value σ x),mul_assoc,← value_mul,hm]
    simp [eval]

theorem substitute_eval (h : value σ x = eval σ g) (q : Sum) :
    eval σ (substitute x g q) = eval σ q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m,b⟩ := t
    rw [substitute,eval_add,term_eval h,ih,eval]

theorem trim_eval (σ : ℕ → K) (p : ℕ) [CharP K p] (q : Sum) :
    eval σ (trim p q) = eval σ q := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    obtain ⟨m,b⟩ := t
    have hz := congrArg (fun a : ℤ => (a:K)) (Int.emod_add_mul_ediv b (p:ℤ))
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero K p,zero_mul,add_zero] at hz
    rw [trim,eval_emit,hz,ih,eval]

theorem plug_eval (h : value σ x = eval σ g) (p : ℕ) [CharP K p] (q : Sum) :
    eval σ (plug p x g q) = eval σ q := by
  unfold plug
  split
  · rename_i ht
    have hg := List.isEmpty_iff.mp ht
    rw [hg,eval] at h
    exact eval_remove h _
  split
  · rw [trim_eval,substitute_eval h]
  rfl

theorem next (hz : Zeroes σ fs) (h : value σ x = eval σ g) (p : ℕ) [CharP K p] :
    Zeroes σ (fs.map (plug p x g)) := by
  intro q hq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  rw [plug_eval h,hz _ hf]

end J2.Check.Descent
