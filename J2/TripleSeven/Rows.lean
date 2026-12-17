module

public import J2.TripleSeven.Grid
public import J2.Check.Shear

/-! # The bracket and five low coefficients of the inverse translation -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open Check MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {r s : ℕ} {H : Heads r s} {c d t D E : K}

def sourceTerm (a : ℤ) (m n k l i j : ℕ) : Row :=
  if k = i ∧ l = j then [(m,n,a)] else []

def bracketRows (H : Heads r s) : System := fun i j =>
  localRow r s (grid r r H.p) (grid r s H.q) i j ++
    sourceTerm (-H.j) 1 1 0 3 i j ++
    sourceTerm (-2*H.j) 1 beta 3 2 i j ++ sourceTerm (-2*H.j) 1 alpha 5 2 i j ++
    sourceTerm (-2*H.j) 1 tau 7 2 i j ++ sourceTerm (-H.j) beta beta 6 1 i j ++
    sourceTerm (-2*H.j) alpha beta 8 1 i j ++ sourceTerm (-2*H.j) tau beta 10 1 i j ++
    sourceTerm (-H.j) alpha alpha 10 1 i j ++ sourceTerm (-2*H.j) alpha tau 12 1 i j ++
    sourceTerm (-H.j) tau tau 14 1 i j ++ sourceTerm (-H.j) 1 delta 14 1 i j ++
    sourceTerm (-H.j) 1 eps 16 1 i j

/-- Beyond the bracket only the first three layers of the inverse translation are used. -/
def system (H : Heads r s) : System := fun i j =>
  if j = 4*r ∧ i < 4 then shearRow r (grid r r H.p) beta 0 3 5 i 0
  else if 4*s ≤ j ∧ j ≤ 4*s+1 ∧ i < 4 then shearRow s (grid r s H.q) beta 0 3 5 i (j-4*s)
  else bracketRows H i j

theorem row_append (σ : ℕ → K) (p q : Row) :
    rowValue σ (p++q) = rowValue σ p + rowValue σ q := by simp [rowValue]

theorem source_read (σ : ℕ → K) (a : ℤ) (m n k l i j : ℕ) :
    rowValue σ (sourceTerm a m n k l i j) =
      entry (C ((a:K)*value σ m*value σ n)*(x K^k*y K^l)) i j := by
  rw [sourceTerm,entry_monomial]
  split <;> simp [rowValue]

theorem Reduced.bracket (g : Reduced H P Q c d t D E) :
    Solution (inputs P Q c d t D E) (bracketRows H) := by
  intro i j
  simp only [bracketRows,row_append,source_read,local_row g.grids.1 g.grids.2,g.source,
    value_one,alpha_read,beta_read,tau_read,delta_read,eps_read,← entry_add]
  suffices he : ∀ a : Plane K, a = 0 → entry a i j = 0 from by
    apply he
    simp only [motion,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,map_mul,map_one,map_neg,map_intCast,map_ofNat]
    ring
  rintro _ rfl
  simp [entry]

theorem Shape.regular {e i j : ℕ} (g : Shape P e d) (h : i+5*j < 5*(e/5)) :
    entry (subst (x K) (trim d) P) i j = 0 := by
  by_contra hn
  have ht := g.reg _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at ht
  omega

theorem Reduced.solution (g : Reduced H P Q c d t D E) :
    Solution (inputs P Q c d t D E) (system H) := by
  have hv := H.ratio
  unfold Ratio at hv
  intro i j
  unfold system
  split
  · rw [shear_row g.grids.1 g.left.degree,beta_read,show value (inputs P Q c d t D E) 0 = 0 by rfl,map_zero,zero_mul,sub_zero]
    exact g.left.regular (by omega)
  split
  · rw [shear_row g.grids.2 g.right.degree,beta_read,show value (inputs P Q c d t D E) 0 = 0 by rfl,map_zero,zero_mul,sub_zero]
    exact g.right.regular (by omega)
  exact g.bracket i j

end J2.TripleSeven
