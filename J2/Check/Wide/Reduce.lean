module

public import J2.Check.Wide.Sparse

/-! # Evaluation-preserving reduction by monomial identities -/

@[expose] public section
namespace J2.Check.Wide

/-- Split off terms divisible by a particular monomial, removing the monomial. -/
def peel (m : ℕ) : Expr → Expr × Expr
  | [] => ([],[])
  | (k,w)::l =>
    let z := peel m l
    if k%m == 0 then (z.1,(k/m,w)::z.2) else ((k,w)::z.1,z.2)

def reduce (m : ℕ) (r : Expr) : ℕ → Expr → Expr
  | 0, s => s
  | n+1, s =>
    let z := peel m s
    if z.2.isEmpty then z.1 else merge z.1 (reduce m r n (mul r z.2))

abbrev Rules := List (ℕ × Expr)

def normal (n : ℕ) (s : Expr) : Rules → Expr
  | [] => s
  | (m,r)::l => normal n (reduce m r n s) l

variable {K : Type*} [Field K] {x u v : K} {σ : ℕ → K} {s r : Expr}
    {m p : ℕ} {l : Rules}

def Valid (σ : ℕ → K) (x : K) (l : Rules) : Prop :=
  ∀ a ∈ l, Means σ x a.2 (value σ a.1)

theorem Means.peel_ok (h : Means σ x s u) (m : ℕ) :
    ∃ v w : K, Means σ x (peel m s).1 v ∧ Means σ x (peel m s).2 w ∧
      u = v+value σ m*w := by
  induction h with
  | nil => exact ⟨0,0,.nil,.nil,by ring⟩
  | @cons s k b z w hb hw ih =>
    obtain ⟨v,q,hv,hq,rfl⟩ := ih
    rw [peel]
    split
    · rename_i hk
      have he := value_mul σ m (k/m)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hk))] at he
      exact ⟨_,_,hv,.cons hb hq,by rw [he]; ring⟩
    exact ⟨_,_,.cons hb hv,hq,by ring⟩

theorem Means.reduce_ok (h : Means σ x s u) (hr : Means σ x r (value σ m)) (n : ℕ) :
    Means σ x (reduce m r n s) u := by
  induction n generalizing s u with
  | zero => exact h
  | succ n ih =>
    obtain ⟨v,w,hv,hw,rfl⟩ := h.peel_ok m
    rw [reduce]
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he] at hw
      cases hw
      simpa using hv
    exact hv.add (ih (hr.prod hw))

theorem Means.normal_ok (h : Means σ x s u) (hl : Valid σ x l) (n : ℕ) :
    Means σ x (normal n s l) u := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih =>
    rcases a with ⟨m,r⟩
    exact ih (h.reduce_ok (hl (m,r) List.mem_cons_self) n)
      (fun a ha => hl a (List.mem_cons_of_mem _ ha))

def check (p : ℕ) (l : Rules) (s : Expr) : Bool := vanish p (normal 10 s l)

theorem Means.check_ok [CharP K p] (h : Means σ x s u) (hl : Valid σ x l) (hp : p ≤ 2048)
    (he : check p l s = true) : u = 0 :=
  (h.normal_ok hl 10).zero hp he

theorem valid_nil (σ : ℕ → K) (x : K) : Valid σ x [] := by simp [Valid]

theorem Valid.cons (h : Means σ x r (value σ m)) (hl : Valid σ x l) :
    Valid σ x ((m,r)::l) := by
  rintro a ha
  rcases List.mem_cons.mp ha with ha|ha
  · subst a; exact h
  exact hl _ ha

end J2.Check.Wide
