module

public import J2.Check.Packed

/-! # Sparse multivariate polynomials with packed univariate coefficients -/

@[expose] public section
namespace J2.Check.Packed

abbrev Expr := List (ℕ × Word)

def put (m : ℕ) (a : Word) : Expr → Expr
  | [] => [(m,a)]
  | (n,b)::r => if m == n then (m,plus a b)::r else (n,b)::put m a r

def merge : Expr → Expr → Expr
  | [], q => q
  | (m,a)::s, q => put m a (merge s q)

def scale (m : ℕ) (a : Word) (r : Expr) :=
  r.map fun x => (m*x.1,prod a x.2)

def mul : Expr → Expr → Expr
  | [], _ => []
  | (m,a)::s, q => merge (scale m a q) (mul s q)

def load (l : Codes) : Expr := l.map fun x => (x.1,read 64 x.2)

def vanish (p : ℕ) (r : Expr) := r.all fun x => check p x.2

variable {K : Type*} [Field K] {σ : ℕ → K} {k p : ℕ} {s q : Expr} {u v : K} {a : Word}

def Means (σ : ℕ → K) (k : ℕ) : Expr → K → Prop
  | [], z => z = 0
  | (m,b)::r, z => ∃ t w, Encodes (value σ k) b t ∧ Means σ k r w ∧ z = value σ m*t + w

theorem Means.atom (m : ℕ) (h : Encodes (value σ k) a u) :
    Means σ k [(m,a)] (value σ m*u) :=
  ⟨u,0,h,rfl,(add_zero _).symm⟩

theorem Means.put (h : Means σ k s v) (m : ℕ) (h₁ : Encodes (value σ k) a u) :
    Means σ k (Packed.put m a s) (value σ m*u+v) := by
  induction s generalizing v with
  | nil =>
    rw [Means] at h
    rw [h,add_zero]
    exact atom m h₁
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [Packed.put]
    split
    · rename_i he
      rw [beq_iff_eq] at he
      subst n
      exact ⟨u+x,y,h₁.add hb,hy,by ring⟩
    exact ⟨x,_,hb,ih hy,by ring⟩

theorem Means.merge (h : Means σ k s u) (g : Means σ k q v) :
    Means σ k (Packed.merge s q) (u+v) := by
  induction s generalizing u with
  | nil =>
    rw [Means] at h
    rwa [h,zero_add,Packed.merge]
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [add_assoc,Packed.merge]
    exact (ih hy).put n hb

theorem Means.scale (h : Means σ k s v) (m : ℕ) (h₁ : Encodes (value σ k) a u) :
    Means σ k (Packed.scale m a s) (value σ m*u*v) := by
  induction s generalizing v with
  | nil =>
    rw [Means] at h
    rw [h,mul_zero]; rfl
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [Packed.scale,List.map_cons,Means]
    refine ⟨_,_,h₁.mul hb,ih hy,?_⟩
    rw [value_mul]; ring

theorem Means.mul (h : Means σ k s u) (g : Means σ k q v) :
    Means σ k (Packed.mul s q) (u*v) := by
  induction s generalizing u with
  | nil =>
    rw [Means] at h
    rw [h,zero_mul]; rfl
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [add_mul,Packed.mul]
    exact (g.scale n hb).merge (ih hy)

theorem load_ok (σ : ℕ → K) (k : ℕ) (l : Codes) :
    Means σ k (load l) (eval σ (unpack k l)) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨n,j⟩ := t
    rw [unpack_cons]
    exact ⟨_,_,read_ok _ _ _ _,ih,rfl⟩

theorem Means.zero [CharP K p] (h : Means σ k s u) (ht : vanish p s = true) : u = 0 := by
  induction s generalizing u with
  | nil => exact h
  | cons t s ih =>
    obtain ⟨n,b⟩ := t
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [vanish,List.all_cons,Bool.and_eq_true] at ht
    rw [hb.zero ht.1,ih hy ht.2,mul_zero,zero_add]

end J2.Check.Packed
