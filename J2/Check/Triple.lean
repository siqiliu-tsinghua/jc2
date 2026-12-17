module

public import J2.Check.Bracket
public import J2.Check.Jet

/-! # Trilinear equations from polynomial multiples of Jacobians -/

@[expose] public section
noncomputable section
namespace J2.Check

variable {K : Type*} [Field K] {σ : ℕ → K} {p q r : Table} {P Q R : Plane K}

def pair (p q : Table) (i j : ℕ) := expand [] 1 (bracket p q i j)

def triple (r p q : Table) (i j : ℕ) :=
  foldSums ((List.range (i+1)).map fun k =>
    foldSums ((List.range (j+1)).map fun l =>
      times (r k l) (pair p q (i-k) (j-l))))

theorem pair_ok (hp : Represents σ p P) (hq : Represents σ q Q) (i j : ℕ) :
    eval σ (pair p q i j) = -entry (x K*y K*jac P Q) i j := by
  have hd : Holds σ [] := by simp [Holds]
  rw [pair,hd.expand,row_bracket hp hq,Nat.cast_one,one_mul]

theorem triple_ok (hr : Represents σ r R)
    (hp : Represents σ p P) (hq : Represents σ q Q) (i j : ℕ) :
    eval σ (triple r p q i j) = -entry (R*(x K*y K*jac P Q)) i j := by
  have he (t : Term) (a : Sum) : eval σ (times t a) = t.2*value σ t.1*eval σ a :=
    eval_times σ t.1 t.2 _
  unfold Represents at hr
  simp only [triple,eval_range,he,pair_ok hp hq,hr,entry_mul R,mul_neg,Finset.sum_neg_distrib]

end J2.Check
