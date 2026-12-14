module

public import J2.Check.PackedRow

/-! # Substituting monomial factors in packed identities -/

@[expose] public section
noncomputable section
namespace J2.Check.Packed

def residue (p : ℕ) (z : ℤ) := lit (z%(p:ℤ)).toNat

def power : ℕ → Word
  | 0 => lit 1
  | n+1 => prod indet (power n)

def liftSum (p : ℕ) (s : Check.Sum) : Expr :=
  s.map fun t => (t.1,residue p t.2)

/-- Change one occurrence of a factor x to a product of the monomial y
and a polynomial in the distinguished parameter. -/
def replaceFactor (x y : ℕ) (a : Word) : Expr → Expr
  | [] => []
  | (m,b)::s =>
    let t := replaceFactor x y a s
    if m%x == 0 then put (m/x*y) (prod a b) t else put m b t

variable {K : Type*} [Field K] {σ : ℕ → K} {k p x y : ℕ} {s : Expr} {u v : K} {a : Word}

theorem power_ok (r : K) (n : ℕ) : Encodes r (power n) (r^n) := by
  induction n with
  | zero => rw [pow_zero]; exact word_one _
  | succ n ih => rw [pow_succ']; exact (variable_word r).mul ih

theorem residue_ok [CharP K p] (hp : 0 < p) (r : K) (z : ℤ) :
    Encodes r (residue p z) (z:K) := by
  have h := constant r (z%(p:ℤ)).toNat
  rwa [char_cast hp] at h

theorem lift_ok [CharP K p] (hp : 0 < p) (σ : ℕ → K) (k : ℕ) (s : Check.Sum) :
    Means σ k (liftSum p s) (eval σ s) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨m,z⟩ := t
    exact ⟨_,_,residue_ok hp _ _,ih,by rw [eval,mul_comm]⟩

theorem Means.replaceFactor (h : Means σ k s v) (he : Encodes (value σ k) a u)
    (hm : value σ x = value σ y*u) :
    Means σ k (Packed.replaceFactor x y a s) v := by
  induction s generalizing v with
  | nil => exact h
  | cons t s ih =>
    obtain ⟨m,b⟩ := t
    obtain ⟨w,v,hb,hv,rfl⟩ := h
    simp only [Packed.replaceFactor,beq_iff_eq]
    split
    · rename_i hd
      have ht := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
      have hf := (ih hv).put (m/x*y) (he.mul hb)
      rw [value_mul,← mul_assoc,mul_assoc (value σ (m/x)) _ u,
        ← hm,← value_mul,ht] at hf
      exact hf
    exact (ih hv).put _ hb

theorem Means.term (σ : ℕ → K) (k m : ℕ) :
    Means σ k [(m,lit 1)] (value σ m) := by
  simpa using Means.atom (σ := σ) (k := k) m (word_one _)

theorem Means.scalar (h : Means σ k s v) (he : Encodes (value σ k) a u) :
    Means σ k (Packed.scale 1 a s) (u*v) := by
  have hf := h.scale 1 he
  rwa [value_one,one_mul] at hf

theorem Relations.cons {ps : List Expr} (h : Relations σ k ps) (he : Means σ k s 0) :
    Relations σ k (s::ps) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|ht
  · exact he
  exact h _ ht

theorem Relations.append {ps qs : List Expr} (h : Relations σ k ps) (g : Relations σ k qs) :
    Relations σ k (ps++qs) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h _) (g _)

/-- Multipliers use 16-bit input coefficients. As with smaller literals,
the kernel verifies the identity with carry-free 64-bit coefficients. -/
def wide : ℕ → ℕ → Word
  | 0, _ => lit 0
  | n+1, i => if i == 0 then lit 0
    else plus (lit (i%65536)) (prod indet (wide n (i/65536)))

theorem wide_ok (t : K) (n i : ℕ) : ∃ y, Encodes t (wide n i) y := by
  induction n generalizing i with
  | zero => exact ⟨0,word_zero _⟩
  | succ n ih =>
    rw [wide]
    split
    · exact ⟨0,word_zero _⟩
    obtain ⟨_,h⟩ := ih (i/65536)
    exact ⟨_,(constant t _).add ((variable_word t).mul h)⟩

def wideSum (ps : List Expr) : Multipliers → Expr
  | [] => []
  | (i,m,c)::l => merge (scale m (wide 32 c) (ps[i]?.getD [])) (wideSum ps l)

def force (p : ℕ) (ps : List Expr) (x : ℕ) (l : Multipliers) :=
  vanish p (put x (lit 1) (wideSum ps l))

theorem Relations.wideSum {ps : List Expr} (h : Relations σ k ps) (l : Multipliers) :
    Means σ k (Packed.wideSum ps l) 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨j,m,c⟩ := t
    have hv : Means σ k (ps[j]?.getD []) 0 := by
      cases he : ps[j]? with
      | none => rfl
      | some r => exact h _ (List.mem_of_getElem? he)
    obtain ⟨u,hu⟩ := wide_ok (value σ k) 32 c
    have ht := (hv.scale m hu).merge ih
    rw [mul_zero,add_zero] at ht
    exact ht

theorem Relations.force [CharP K p] {ps : List Expr} {l : Multipliers} (h : Relations σ k ps)
    (he : Packed.force p ps x l = true) : value σ x = 0 := by
  have ht := (h.wideSum l).put x (word_one _)
  simpa using ht.zero he

theorem Relations.square [CharP K p] {ps : List Expr} {l : Multipliers} (h : Relations σ k ps)
    (he : Packed.force p ps (x*x) l = true) : value σ x = 0 := by
  have hh := h.force he
  rw [value_mul] at hh
  exact mul_self_eq_zero.mp hh

end J2.Check.Packed
