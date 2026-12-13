module

public import J2.TwoSeven.Grid

/-! # The inhomogeneous rows for the moving source -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {h d : K}

def sourceTerm (a : ℤ) (n i j : ℕ) : Row :=
  if 2*n = i ∧ 1 = j then [(delta^n,1,a)] else []

def system : System := fun i j =>
  localRow 2 3 (grid 2 headP) (grid 3 headQ) i j ++
    sourceTerm (-181) 0 i j ++ sourceTerm 905 1 i j ++ sourceTerm (-1810) 2 i j ++
    sourceTerm 1810 3 i j ++ sourceTerm (-905) 4 i j ++ sourceTerm 181 5 i j

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]

theorem source_read (P Q : Plane K) (h d : K) (a : ℤ) (n i j : ℕ) :
    rowValue (inputs P Q h d) (sourceTerm a n i j) =
      entry (C ((a:K)*d^n)*(x K^(2*n)*y K^1)) i j := by
  rw [sourceTerm,entry_monomial]
  split <;> simp [rowValue,value_pow,delta_read,value_one]

theorem Reduced.solution (g : Reduced P Q h d) : Solution (inputs P Q h d) system := by
  intro i j
  simp only [system,row_append,source_read,local_row g.grids.1 g.grids.2,g.source,← entry_add]
  suffices e : ∀ a : Plane K, a = 0 → entry a i j = 0 from by
    apply e
    simp only [map_mul,map_pow,map_intCast,map_ofNat]
    ring
  rintro _ rfl
  simp [entry]

end J2.TwoSeven
