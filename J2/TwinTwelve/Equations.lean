module

public import J2.TwinTwelve.Encoded
public import J2.Check.Substitute

/-! # The full Jacobian as a family of exact sparse equations -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Check

namespace Finite

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d t u v z J L N : K}
    {p q l e i j : ℕ} {g r : K} {σ : ℕ → K}

def spot (i j k m s : ℕ) (d : ℤ) : Check.Sum :=
  if k = i ∧ m = j then [(s,d)] else []

theorem eval_append (σ : ℕ → K) (p q : Check.Sum) :
    eval σ (p++q) = eval σ p + eval σ q := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => obtain ⟨k,d⟩ := t; simp [eval,ih,add_assoc]

def rhsCode (i j : ℕ) : Check.Sum :=
  spot i j 0 0 (label 6) 1 ++
  spot i j 1 0 (label 7) 1 ++
  spot i j 1 0 (label 0*label 1*label 1) 1 ++
  spot i j 2 0 (label 0*label 1*label 2) 2 ++
  spot i j 3 0 (label 0*label 2*label 2) 1 ++
  spot i j 3 0 (label 0*label 1*label 3) 2 ++
  spot i j 4 0 (label 0*label 2*label 3) 2 ++
  spot i j 5 0 (label 0*label 3*label 3) 1 ++
  spot i j 4 1 (label 0*label 1) 2 ++
  spot i j 5 1 (label 0*label 2) 2 ++
  spot i j 6 1 (label 0*label 3) 2 ++
  spot i j 7 2 (label 0) 1

def equation (p q i j : ℕ) : Check.Sum :=
  add (expand [] 1 (bracket (column p q 2) (column p q 3) (i+1) (j+1))) (rhsCode i j)

theorem eval_spot (σ : ℕ → K) (i j k m s : ℕ) (d : ℤ) :
    eval σ (spot i j k m s d) = if k = i ∧ m = j then d*value σ s else 0 := by
  simp only [spot]
  split <;> simp [eval]

theorem expand_source (J L N a b c : K) :
    x K*y K*rhs J L N a b c =
      MvPolynomial.C (J)*(x K^(0+1)*y K^(0+1))+
      MvPolynomial.C (L)*(x K^(1+1)*y K^(0+1))+
      MvPolynomial.C (N*a*a)*(x K^(1+1)*y K^(0+1))+
      MvPolynomial.C (2*N*a*b)*(x K^(2+1)*y K^(0+1))+
      MvPolynomial.C (N*b*b)*(x K^(3+1)*y K^(0+1))+
      MvPolynomial.C (2*N*a*c)*(x K^(3+1)*y K^(0+1))+
      MvPolynomial.C (2*N*b*c)*(x K^(4+1)*y K^(0+1))+
      MvPolynomial.C (N*c*c)*(x K^(5+1)*y K^(0+1))+
      MvPolynomial.C (2*N*a)*(x K^(4+1)*y K^(1+1))+
      MvPolynomial.C (2*N*b)*(x K^(5+1)*y K^(1+1))+
      MvPolynomial.C (2*N*c)*(x K^(6+1)*y K^(1+1))+
      MvPolynomial.C (N)*(x K^(7+1)*y K^(2+1)) := by
  simp only [rhs,map_mul,map_ofNat]
  ring

structure Values (σ : ℕ → K) (J L N a b c : K) : Prop where
  vN : value σ (label 0) = N
  va : value σ (label 1) = a
  vb : value σ (label 2) = b
  vc : value σ (label 3) = c
  vJ : value σ (label 6) = J
  vL : value σ (label 7) = L

theorem Values.source (h : Values σ J L N a b c) (i j : ℕ) :
    eval σ (rhsCode i j) = entry (x K*y K*rhs J L N a b c) (i+1) (j+1) := by
  rw [expand_source]
  simp only [rhsCode,eval_append,eval_spot,value_mul,h.vN,h.va,h.vb,h.vc,h.vJ,h.vL,
    entry_add,entry_monomial,Int.cast_one,Int.cast_ofNat,one_mul,Nat.add_right_cancel_iff]
  simp only [← mul_assoc]

def Rows (p q : ℕ) (σ : ℕ → K) := ∀ i j : ℕ, eval σ (equation p q i j) = 0

theorem rows_of (h : Scaled p q l P Q J L N a b c) (g r : K) :
    Rows p q (assign P Q J L N a b c g r) := by
  let σ := assign P Q J L N a b c g r
  have h₁ : Represents σ (column p q 2) P :=
    represents (P := P) (Q := Q) (e := 2) (.inl rfl) h.left
  have h₂ : Represents σ (column p q 3) Q :=
    represents (P := P) (Q := Q) (e := 3) (.inr rfl) h.right
  have hv : Values σ J L N a b c := by
    constructor <;> simp (disch := decide) only [σ,read_label] <;> rfl
  have h₀ : Holds σ [] := by simp [Holds]
  intro i j
  change eval σ _ = _
  rw [equation,eval_add,h₀.expand,row_bracket h₁ h₂,h.source_eq,hv.source,
    Nat.cast_one,one_mul,neg_add_cancel]

structure Exact (p q l : ℕ) (σ : ℕ → K) : Prop where
  rows : Rows p q σ
  last : value σ (tag 3 (q*3) (l*3)) ≠ 0
  nn : value σ (label 0) ≠ 0
  bn : value σ (label 2) ≠ 0
  jn : value σ (label 6) ≠ 0
  mid : value σ (tag 2 q (8-p)) = 0 ∨ value σ (tag 2 q (8-p)) = -2

theorem exact_of (h : Scaled p q l P Q J L N a b c) (hq : q ≤ 4) (hl : l ≤ 4) (g r : K) :
    Exact p q l (assign P Q J L N a b c g r) := by
  refine ⟨rows_of h g r,?_,?_,?_,?_,?_⟩
  · rw [read_tag _ _ _ _ _ _ _ _ _ _ (.inr rfl) (by omega) (by omega)]
    exact h.right.corner
  · rw [read_label _ _ _ _ _ _ _ _ _ _ (by decide)]; exact h.nn
  · rw [read_label _ _ _ _ _ _ _ _ _ _ (by decide)]; exact h.bn
  · rw [read_label _ _ _ _ _ _ _ _ _ _ (by decide)]; exact h.jn
  · rw [read_tag _ _ _ _ _ _ _ _ _ _ (.inl rfl) (by omega) (by omega)]
    exact h.mid

end Finite

end J2.TwinTwelve
