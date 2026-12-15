module

public import J2.Check.PackedReplace

/-! # Checking large homogeneous relations with a binary search tree -/

@[expose] public section
namespace J2.Check.Packed

/-- Each node contributes one monomial. Ordering affects only the time
needed to combine equal monomials, and is irrelevant to soundness. -/
inductive Terms
  | nil
  | node (left : Terms) (key : ℕ) (coefficient : Word) (right : Terms)

namespace Terms

def insert (m : ℕ) (a : Word) : Terms → Terms
  | .nil => .node .nil m a .nil
  | .node l n b r =>
    if m == n then .node l m (plus a b) r
    else if m < n then .node (insert m a l) n b r
    else .node l n b (insert m a r)

def collect : Expr → Terms → Terms
  | [], t => t
  | (m,a)::s, t => insert m a (collect s t)

def combination (ps : List Expr) : Multipliers → Terms
  | [] => .nil
  | (i,m,c)::l => collect (scale m (wide 32 c) (ps[i]?.getD [])) (combination ps l)

def vanishes (p : ℕ) : Terms → Bool
  | .nil => true
  | .node l _ b r => check p b && vanishes p l && vanishes p r

def test (p : ℕ) (ps : List Expr) (x : ℕ) (l : Multipliers) :=
  vanishes p (insert x (lit 1) (combination ps l))

variable {K : Type*} [Field K] {σ : ℕ → K} {p k : ℕ} {s : Expr}
  {a : Word} {u v : K} {t : Terms}

def Represents (σ : ℕ → K) (k : ℕ) : Terms → K → Prop
  | .nil, z => z = 0
  | .node l m b r, z => ∃ w x y, Encodes (value σ k) b w ∧
    Represents σ k l x ∧ Represents σ k r y ∧ z = value σ m*w + x + y

theorem Represents.insert (h : Represents σ k t v) (m : ℕ) (hu : Encodes (value σ k) a u) :
    Represents σ k (t.insert m a) (value σ m*u + v) := by
  induction t generalizing v with
  | nil =>
    rw [Represents] at h
    exact ⟨u,0,0,hu,rfl,rfl,by simp [h]⟩
  | node l n b r hl hr =>
    obtain ⟨w,x,y,hb,hx,hy,rfl⟩ := h
    rw [Terms.insert]
    split
    next e =>
      rw [beq_iff_eq] at e
      subst n
      exact ⟨_,_,_,hu.add hb,hx,hy,by ring⟩
    split
    · exact ⟨_,_,_,hb,hl hx,hy,by ring⟩
    exact ⟨_,_,_,hb,hx,hr hy,by ring⟩

theorem Represents.collect (h : Represents σ k t v) (hs : Means σ k s u) :
    Represents σ k (Terms.collect s t) (u+v) := by
  induction s generalizing u with
  | nil =>
    rw [Means] at hs
    rwa [hs,zero_add,Terms.collect]
  | cons q s ih =>
    obtain ⟨m,b⟩ := q
    obtain ⟨x,y,hb,hy,rfl⟩ := hs
    rw [add_assoc,Terms.collect]
    exact (ih hy).insert m hb

theorem combination_ok {ps : List Expr} (h : Relations σ k ps) (l : Multipliers) :
    Represents σ k (combination ps l) 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i,m,c⟩ := e
    have hv : Means σ k (ps[i]?.getD []) 0 := by
      cases he : ps[i]? with
      | none => rfl
      | some r => exact h _ (List.mem_of_getElem? he)
    obtain ⟨u,hu⟩ := wide_ok (value σ k) 32 c
    have ht := ih.collect (hv.scale m hu)
    rw [mul_zero,add_zero] at ht
    exact ht

theorem Represents.zero [CharP K p] (h : Represents σ k t v) (ht : vanishes p t = true) :
    v = 0 := by
  induction t generalizing v with
  | nil => exact h
  | node l m b r il ir =>
    obtain ⟨w,x,y,hb,hx,hy,rfl⟩ := h
    simp only [vanishes,Bool.and_eq_true] at ht
    rw [hb.zero ht.1.1,il hx ht.1.2,ir hy ht.2,mul_zero,zero_add,zero_add]

theorem force [CharP K p] {ps : List Expr} {l : Multipliers} {x : ℕ}
    (h : Relations σ k ps) (he : test p ps x l = true) : value σ x = 0 := by
  have ht := (combination_ok h l).insert x (word_one _)
  simpa using ht.zero he

end Terms

end J2.Check.Packed
