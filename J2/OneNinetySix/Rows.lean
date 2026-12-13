module

public import J2.OneNinetySix.Grid
public import J2.Check.Shear

/-! # Jacobian and regularity equations for the reversed quartic and septic -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E : K}

def sourceTerm (a : ℤ) (m n k l i j : ℕ) : Row :=
  if k = i ∧ l = j then [(m,n,a)] else []

def bracketRows : System := fun i j =>
  localRow 4 7 (grid 4 topP) (grid 7 topQ) i j ++
    sourceTerm (-129) 1 1 0 3 i j ++
    sourceTerm (-258) 1 beta 2 2 i j ++ sourceTerm (-258) 1 alpha 3 2 i j ++
    sourceTerm (-258) 1 tau 4 2 i j ++ sourceTerm (-129) beta beta 4 1 i j ++
    sourceTerm (-258) alpha beta 5 1 i j ++ sourceTerm (-258) tau beta 6 1 i j ++
    sourceTerm (-129) alpha alpha 6 1 i j ++ sourceTerm (-258) alpha tau 7 1 i j ++
    sourceTerm (-129) tau tau 8 1 i j ++ sourceTerm (-129) 1 delta 8 1 i j ++
    sourceTerm (-129) 1 eps 9 1 i j

/-- Rows 16, 28 and 29 encode the regularity constraints of the inverse shear. -/
def system : System := fun i j =>
  if j = 16 ∧ i < 4 then shearRow 4 (grid 4 topP) alpha beta 3 2 i 0
  else if 28 ≤ j ∧ i + 4*(j-28) < 7 then shearRow 7 (grid 7 topQ) alpha beta 3 2 i (j-28)
  else bracketRows i j

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]

theorem source_read (σ : ℕ → K) (a : ℤ) (m n k l i j : ℕ) :
    rowValue σ (sourceTerm a m n k l i j) =
      entry (C ((a:K)*value σ m*value σ n)*(x K^k*y K^l)) i j := by
  rw [sourceTerm,entry_monomial]
  split <;> simp [rowValue]

theorem Reduced.bracket (g : Reduced P Q c d t D E) :
    Solution (inputs P Q c d t D E) bracketRows := by
  intro i j
  simp only [bracketRows,row_append,source_read,local_row g.grids.1 g.grids.2,g.source,
    value_one,alpha_read,beta_read,tau_read,delta_read,eps_read,← entry_add]
  suffices he : ∀ a : Plane K, a = 0 → entry a i j = 0 from by
    apply he
    simp only [drift,map_mul,map_one,map_neg,map_intCast,map_ofNat]
    ring
  rintro _ rfl
  simp [entry]

theorem Shape.regular {e i j : ℕ} (g : Shape P e c d) (h : i+4*j < e) :
    entry (subst (x K) (undo c d) P) i j = 0 := by
  by_contra hn
  have ht := g.reg _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Reduced.solution (g : Reduced P Q c d t D E) :
    Solution (inputs P Q c d t D E) system := by
  intro i j
  unfold system
  split
  · rw [shear_row g.grids.1 g.left.degree,alpha_read,beta_read]
    exact g.left.regular (by omega)
  split
  · rw [shear_row g.grids.2 g.right.degree,alpha_read,beta_read]
    exact g.right.regular (by omega)
  exact g.bracket i j

end J2.OneNinetySix
