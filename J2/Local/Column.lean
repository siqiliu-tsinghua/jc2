module

public import J2.Local.Translate
public import J2.Crossing.Column

/-!
# The column chart and its upper bound

For a mixed line of slope data (u,1) the exponent of X is just
R+i−uj. The original total degree controls its (1,u+1)-weight.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {R S u v a b : ℤ} {z : K}

theorem column_source (hp : Bound (mixed u v) P R) (hq : Bound (mixed u v) Q S)
    {d : K} (hj : jac P Q = C d) :
    localJac R S (reindex (mixed u v) R 1 P) (reindex (mixed u v) S 1 Q) =
      C (-(v:K)*d) * x K^(R+S-(u-v)).toNat := by
  have he := hp.reindex_bracket hq 1 0 0
  rw [zero_add,zero_add,mixed_one] at he
  have hy : -(v:Plane K)*x K*C d = monomial (idx 1 0) (-(v:K)*d) := by
    rw [monomial_pair,idx_left,idx_right,pow_zero,pow_one,mul_one,map_mul,map_neg,map_intCast]
    ring
  have hw : weightedEuler (mixed u v) P * pderiv 1 Q -
      pderiv 1 P * weightedEuler (mixed u v) Q = -(v:Plane K)*x K*jac P Q := by
    simp only [weightedEuler,mixed_zero,mixed_one,Int.cast_neg,jac]; ring
  simp only [Int.cast_zero,zero_mul,zero_add,hw,hj,hy] at he
  rw [he,reindex_term,wt_mixed,idx_left,idx_right,pow_zero,mul_one,Nat.cast_zero,Nat.cast_one,
    mul_zero,mul_one,show R+S-u-(0-v) = R+S-(u-v) by omega]

theorem reindex_hit {w : Weight} {m : Exponent} {i : Fin 2}
    (hm : m ∈ (reindex w R i P).support) :
    ∃ n ∈ P.support, m = idx (R-wt w n).toNat (n i) := by
  by_contra! h
  apply mem_support_iff.mp hm
  rw [P.as_sum,map_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [reindex_monomial,coeff_monomial,ite_eq_right (Ne.symm (h n hn))]

theorem Bound.column (hp : Bound (mixed u 1) P R) :
    Bound (dir 1 (u+1)) (reindex (mixed u 1) R 1 P) (R+P.totalDegree) := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  have he := degree_mem hn
  rw [degree_pair] at he
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hn)),wt_mixed]
  have hle : (n 0:ℤ)+n 1 ≤ P.totalDegree := by omega
  linear_combination hle

theorem bound_shiftY {w : Weight} {n : ℕ} (h : n*w 0 ≤ w 1) (z : K) :
    Bound w (shiftY n z) (w 1) :=
  (bound_y K w).add ((((bound_x K w).pow n).C_mul z).mono h)

theorem bound_center {w : Weight} (h : 0 ≤ w 1) (z : K) :
    Bound w (y K+C z) (w 1) :=
  (bound_y K w).add ((bound_C w z).mono h)

theorem centerFace_column (hp : Bound (mixed u 1) P R) (hu : 0 ≤ u+1) (z : K) :
    Bound (dir 1 (u+1)) (centerFace (mixed u 1) R 1 z P) (R+P.totalDegree) :=
  hp.column.subst (bound_x _ _) (bound_center (by rw [dir_one]; exact hu) z)

theorem centerFace_border {w : Weight} {r : ℕ} {α : K}
    (hp : Bound w P R) (he : face w R P = C α * H^r) (z : K) :
    border (centerFace w R 1 z P) =
      Polynomial.C α * ((col H).comp (Polynomial.X+Polynomial.C z))^r := by
  rw [centerFace,border_subst,hp.border_reindex,he,map_add,border_y,border_C]
  change (col _).comp _ = _
  rw [map_mul,map_pow,col_C,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp]

end J2
