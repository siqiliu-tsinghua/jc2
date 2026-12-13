module

public import J2.NinetyNine.EightSupport

/-!
# Reversing the horizontal degree in the eightfold branch

The first variable in the new table is the old root coordinate.
The second is the inverse of the old local parameter.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K}
  {J α : K} {e i j n : ℕ}

open Polynomial in
theorem shape (h : Cluster 8 P Q R f J) : ∃ α : K, α ≠ 0 ∧ f = X^8*(X-C α) := by
  obtain ⟨g,he,hg⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at he
  have hm := (monic_X_pow 8).of_mul_monic_left (show (X^8*g).Monic from he ▸ h.monic)
  have hd := h.deg
  rw [he,natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow] at hd
  rw [← coeff_zero_eq_eval_zero] at hg
  exact ⟨-g.coeff 0,neg_ne_zero.mpr hg,by rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega),← he]⟩

open MvPolynomial

def revX (n : ℕ) (P : Plane K) := subst (y K) (x K) (reindex (dir 1 0) n 1 P)

theorem revX_entry (h : Bound (axis 0) P n) (hj : j ≤ n) (i : ℕ) :
    entry (revX n P) i j = entry P (n-j) i := by
  unfold revX entry
  conv_lhs => rw [P.as_sum,map_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := h d hd
  rw [wt_axis] at ht
  have hmono := monomial_pair (idx (d 1) ((n:ℤ)-((d 0:ℤ)*1+d 1*0)).toNat) (P.coeff d)
  rw [idx_left,idx_right] at hmono
  rw [reindex_term,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
    mul_comm (y K ^ _),wt_dir,← hmono,coeff_monomial,coeff_monomial]
  have he : idx (d 1) ((n:ℤ)-((d 0:ℤ)*1+d 1*0)).toNat = idx i j ↔ d = idx (n-j) i := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨rfl,he⟩; exact exp_ext (by rw [idx_left]; omega) (by simp)
    · rintro rfl; simp only [idx_left,idx_right,true_and]; omega
  simp only [he]

theorem revX_bound (n : ℕ) (P : Plane K) : Bound (axis 1) (revX n P) n := by
  have hb : Bound (axis 0) (reindex (dir 1 0) n 1 P) n := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    rw [wt_axis,idx_left,wt_dir]; omega
  exact hb.subst (bound_y _ _) (bound_x _ _)

theorem revX_jac (heq : localJac 6 9 P Q = C J*x K^13)
    (h₁ : Bound (axis 0) P 6) (h₂ : Bound (axis 0) Q 9) :
    jac (revX 6 P) (revX 9 Q) = -(C J*y K) := by
  have hw : inward 0 (-1) = axis 0 := by funext i; fin_cases i <;> norm_num [axis]
  have hp : Bound (inward 0 (-1)) P 6 := by simpa [hw] using h₁
  have hq : Bound (inward 0 (-1)) Q 9 := by simpa [hw] using h₂
  have he := inward_source hp hq heq
  norm_num [inward] at he
  have ht : jac (reindex (dir 1 0) 6 1 P) (reindex (dir 1 0) 9 1 Q) = C J*x K := by
    apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
    simp only [localJac,radial,Int.cast_zero,zero_mul,zero_sub] at he
    unfold jac
    linear_combination -he
  unfold revX
  have hxy : jac (y K) (x K) = -1 := by rw [jac_swap,jac_x,y,pderiv_X_self]
  norm_num [jac_subst,ht,hxy]

/-- A factor disjoint from the eightfold root and a choice of
weight for the scaled cubic. -/
structure Family (K : Type*) [Field K] where
  poly : Polynomial K
  step : ℕ
  nz : poly.eval 0 ≠ 0

/-- Squarefreeness is needed for the light-root argument, but is not
needed to clear the leading factors or compare the scaled rows. -/
def Family.Simple (F : Family K) : Prop :=
  ∀ z, F.poly.eval z = 0 → (Polynomial.derivative F.poly).eval z ≠ 0

theorem Family.ne (F : Family K) : F.poly ≠ 0 :=
  fun he => F.nz (by rw [he,Polynomial.eval_zero])

def linear (α : K) (ha : α ≠ 0) : Family K :=
  ⟨Polynomial.X-Polynomial.C α,5,by simp [ha]⟩

/-- The bounds on each coefficient before clearing the leading polynomial. -/
structure Block (U : Plane K) (e : ℕ) (F : Family K) : Prop where
  high : Bound (axis 1) U (↑(3*e:ℕ))
  top : slice U (3*e) = (Polynomial.X^8*F.poly)^e
  degree : ∀ j ≤ 3*e, (slice U j).natDegree + (1+5*F.poly.natDegree)*e +
    j*F.step ≤ 3*e*F.step+(3+2*F.poly.natDegree)*j
  low : ∀ i j, (slice U j).coeff i ≠ 0 → 3*j ≤ e+i

theorem block {F : Family K} (hp : Bound (axis 0) P (↑(3*e:ℕ)))
    (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (Polynomial.X^8*F.poly)^e)
    (hdeg : ∀ i j : ℕ, j ≤ 3*e → (i = 0 ∨ idx (3*e-j) i ∈ P.support) →
      i + (1+5*F.poly.natDegree)*e + j*F.step ≤ 3*e*F.step+(3+2*F.poly.natDegree)*j) :
    Block (revX (3*e) P) e F := by
  have hh := revX_bound (3*e) P
  have hm (i j : ℕ) (hne : (slice (revX (3*e) P) j).coeff i ≠ 0) :
      idx (3*e-j) i ∈ P.support ∧ j ≤ 3*e := by
    have hj : j ≤ 3*e := le_of_not_gt (fun h =>
      hne (by rw [hh.slice_zero (by omega),Polynomial.coeff_zero]))
    rw [slice_coeff,revX_entry hp hj] at hne
    exact ⟨mem_support_iff.mpr hne,hj⟩
  refine ⟨hh,?_,?_,?_⟩
  · ext i
    rw [slice_coeff,revX_entry hp le_rfl,Nat.sub_self,← ht,border_coeff,entry]
  · intro j hj
    apply hdeg _ j hj
    by_cases hz : slice (revX (3*e) P) j = 0
    · left; rw [hz,Polynomial.natDegree_zero]
    · exact Or.inr (hm _ _ (by rw [Polynomial.coeff_natDegree]
                               exact Polynomial.leadingCoeff_ne_zero.mpr hz)).1
  · intro i j hn
    obtain ⟨hm,hj⟩ := hm i j hn
    have := hl _ hm
    rw [wt_inward,idx_left,idx_right] at this
    omega

theorem linear_block (ha : α ≠ 0) (hp : Bound (axis 0) P (↑(3*e:ℕ)))
    (hq : Bound (axis 1) P (↑(9*e:ℕ))) (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (Polynomial.X^8*(Polynomial.X-Polynomial.C α))^e) :
    Block (revX (3*e) P) e (linear α ha) := by
  apply block hp hl ht
  intro i j hj hi
  simp only [linear,Polynomial.natDegree_X_sub_C]
  rcases hi with rfl|hi
  · omega
  have := hq _ hi
  rw [wt_axis,idx_right] at this
  omega

theorem reverse_data (h : Cluster 8 P Q R f J) (b : Box P Q) :
    ∃ (α : K) (ha : α ≠ 0), Block (revX 6 P) 2 (linear α ha) ∧
      Block (revX 9 Q) 3 (linear α ha) ∧ jac (revX 6 P) (revX 9 Q) = -(C J*y K) := by
  obtain ⟨α,ha,hf⟩ := shape h
  subst f
  exact ⟨α,ha,linear_block (e := 2) ha (by norm_num; exact b.first) (by norm_num; exact b.left)
    (by norm_num; exact b.lowP) h.first,
    linear_block (e := 3) ha (by norm_num; exact b.second) (by norm_num; exact b.right)
    (by norm_num; exact b.lowQ) h.second,revX_jac h.equation b.first b.second⟩

end J2.NinetyNine.Eight
