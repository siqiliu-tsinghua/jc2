module

public import J2.Check.Bracket
public import J2.Local.Bracket

/-! # Bilinear rows for a local bracket with a linear term in the second variable -/

@[expose] public section
open MvPolynomial
namespace J2.Check

def localRow (r s : ℤ) (p q : Table) (i j : ℕ) : Row :=
  (List.range (i+1)).flatMap fun b =>
    (List.range (j+1)).flatMap fun a =>
      pairRow (p b a) (q (i-b) (j-a))
        ((r-b)*↑(j-a:ℕ)-(a:ℤ)*(s-↑(i-b:ℕ)))

def linearSource (r s : ℤ) (p q : Table) : System := fun i j =>
  if j ≤ 1 ∨ i = 0 ∧ j = 2 then [] else localRow r s p q i j

variable {K : Type*} [Field K] {σ : ℕ → K} {p q : Table} {P Q : Plane K} {r s : ℤ}

theorem entry_radial (r : ℤ) (P : Plane K) (i j : ℕ) :
    entry (radial r P) i j = ((r:K)-i)*entry P i j := by
  rw [radial,← map_intCast (C : K →+* Plane K),entry_sub,entry_scale,
    entry_euler P i j 0,idx_left,sub_mul]

theorem local_row (hp : Represents σ p P) (hq : Represents σ q Q) (r s : ℤ) (i j : ℕ) :
    rowValue σ (localRow r s p q i j) = entry (y K*localJac r s P Q) i j := by
  have he : y K*localJac r s P Q = radial r P*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*radial s Q := by unfold localJac y; ring
  unfold Represents at hp hq
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [localRow,row_range,row_pair,hp,hq,entry_euler,entry_radial,
    idx_right,← Finset.sum_sub_distrib,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem linear_solution (hp : Represents σ p P) (hq : Represents σ q Q)
    (h : ∀ i j : ℕ, 1 < j → (i ≠ 0 ∨ j ≠ 2) → entry (y K*localJac r s P Q) i j = 0) :
    Solution σ (linearSource r s p q) := by
  intro i j
  unfold linearSource
  split
  · simp [rowValue]
  · rw [local_row hp hq]
    exact h i j (by omega) (by omega)

end J2.Check
