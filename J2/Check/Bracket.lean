module

public import J2.Check.Step
public import J2.Coefficients.Plane
public import J2.Calculus

/-! # Bilinear rows obtained by coefficient extraction from the Jacobian -/

@[expose] public section
open MvPolynomial
namespace J2.Check

abbrev Table := ℕ → ℕ → Term

def pairRow (u v : Term) (d : ℤ) : Row :=
  let c := d*u.2*v.2
  if c == 0 then [] else [(u.1,v.1,c)]

def bracket (p q : Table) (i j : ℕ) : Row :=
  (List.range (i+1)).flatMap fun b =>
    (List.range (j+1)).flatMap fun a =>
      pairRow (p b a) (q (i-b) (j-a)) ((a:ℤ)*((i-b:ℕ):ℤ)-(b:ℤ)*((j-a:ℕ):ℤ))

/-- For a monomial Jacobian of exponents (r,s) omit its one exceptional equation. -/
def away (p q : Table) (r s : ℕ) : System := fun i j =>
  if i == r+1 && j == s+1 then [] else bracket p q i j

variable {K : Type*} [Field K] {σ : ℕ → K} {p q : Table} {P Q : Plane K}

def Represents (σ : ℕ → K) (p : Table) (P : Plane K) : Prop :=
  ∀ i j, ((p i j).2:K)*value σ (p i j).1 = entry P i j

theorem row_range (σ : ℕ → K) (f : ℕ → Row) (n : ℕ) :
    rowValue σ ((List.range n).flatMap f) =
      ∑ a ∈ Finset.range n, rowValue σ (f a) := by
  induction n with
  | zero => simp [rowValue]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,Finset.sum_range_succ,← ih]
    simp [rowValue]

theorem row_pair (σ : ℕ → K) (u v : Term) (d : ℤ) :
    rowValue σ (pairRow u v d) = (d:K)*(u.2*value σ u.1)*(v.2*value σ v.1) := by
  have he : rowValue σ (pairRow u v d) = ((d*u.2*v.2:ℤ):K)*value σ u.1*value σ v.1 := by
    simp only [pairRow,beq_iff_eq]
    split
    · rename_i h
      simp [h,rowValue]
    · simp [rowValue]
  rw [he,Int.cast_mul,Int.cast_mul]
  ring

theorem entry_euler (P : Plane K) (i j : ℕ) (l : Fin 2) :
    entry (X l * pderiv l P) i j = ((idx i j l):K)*entry P i j := by
  simp only [entry,coeff_X_mul',Finsupp.mem_support_iff]
  split
  · rename_i hn
    have hle : Finsupp.single l 1 ≤ idx i j := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr hn
    rw [coeff_pderiv,tsub_add_cancel_of_le hle,Finsupp.tsub_apply,
      Finsupp.single_eq_same,← Nat.cast_one (R := K),← Nat.cast_add,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn),mul_comm]
  · rename_i hn
    simp [not_ne_iff.mp hn]

theorem row_bracket (hp : Represents σ p P) (hq : Represents σ q Q) (i j : ℕ) :
    rowValue σ (bracket p q i j) = -entry (x K*y K*jac P Q) i j := by
  have he : x K*y K*jac P Q = (X 0*pderiv 0 P)*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*(X 0*pderiv 0 Q) := by
    unfold jac x y
    ring
  unfold Represents at hp hq
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [bracket,row_range,row_pair,hp,hq,entry_euler,
    idx_left,idx_right,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem solution {J : K} {r s : ℕ} (hp : Represents σ p P) (hq : Represents σ q Q)
    (hj : jac P Q = C J*(x K^r*y K^s)) : Solution σ (away p q r s) := by
  intro i j
  simp only [away,Bool.and_eq_true,beq_iff_eq]
  split
  · simp [rowValue]
  · rename_i hn
    rw [row_bracket hp hq,hj,
      show x K*y K*(C J*(x K^r*y K^s)) = C J*(x K^(r+1)*y K^(s+1)) by ring,
      entry_monomial,ite_eq_right (fun h => hn ⟨h.1.symm,h.2.symm⟩),neg_zero]

end J2.Check
