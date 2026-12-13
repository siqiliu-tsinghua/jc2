module

public import J2.Moment.Bound
public import J2.Poles.Reverse

/-! # Reversing both coordinates and interchanging their roles

The point at infinity of the old column becomes the origin in X. The
new vertical variable is the inverse of the old horizontal variable.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment

variable {K : Type*} [Field K] {P Q : Plane K} {m n M N i j u v k : ℕ}

structure Box (P : Plane K) (m M : ℕ) : Prop where
  left : Bound (axis 0) P m
  right : Bound (axis 1) P M

def turn (m M : ℕ) : Plane K →ₗ[K] Plane K :=
  (reindex (axis 1) M 0).comp (reindex (axis 0) m 1)

theorem turn_monomial (m M : ℕ) (d : Exponent) (a : K) :
    turn m M (monomial d a) = monomial (idx (M-d 1) (m-d 0)) a := by
  simp [turn,reindex_monomial]

theorem turn_hit {d : Exponent} (h : d ∈ (turn m M P).support) :
    ∃ v ∈ P.support, d = idx (M-v 1) (m-v 0) := by
  obtain ⟨t,ht,rfl⟩ := reindex_hit (P := reindex (axis 0) m 1 P) h
  obtain ⟨v,hv,rfl⟩ := reindex_hit ht
  exact ⟨v,hv,by simp⟩

theorem turn_bound (m M : ℕ) (P : Plane K) : Box (turn m M P) M m := by
  constructor <;> intro t ht <;> obtain ⟨v,_,rfl⟩ := turn_hit ht <;> simp

theorem turn_low (h : x K^k ∣ P) (he : m+1 = k+n) (hn : 0 < n) (M : ℕ) :
    Low (turn m M P) n := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := turn_hit ht
  have hi : k ≤ d 0 := by
    by_contra! hl
    have := x_dvd_entry h hl (d 1)
    rw [entry,idx_eta] at this
    exact mem_support_iff.mp hd this
  rw [wt_axis,idx_right]
  omega

theorem Box.mul (hp : Box P m M) (hq : Box Q n N) : Box (P*Q) (m+n) (M+N) :=
  ⟨by rw [Nat.cast_add]; exact hp.left.mul hq.left,
    by rw [Nat.cast_add]; exact hp.right.mul hq.right⟩

theorem Box.turn_mul (hp : Box P m M) (hq : Box Q n N) :
    turn (m+n) (M+N) (P*Q) = turn m M P * turn n N Q := by
  simp only [turn,LinearMap.comp_apply,Nat.cast_add,
    hp.left.reindex_mul hq.left,(reindex_y _ hp.right).reindex_mul (reindex_y _ hq.right)]

theorem Box.read (hp : Box P m M) (hi : i+v = m) (hj : j+u = M) :
    entry (turn m M P) u v = entry P i j := by
  unfold entry
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h₁ := hp.left d hd
  have h₂ := hp.right d hd
  rw [wt_axis] at h₁ h₂
  rw [turn_monomial,coeff_monomial,coeff_monomial]
  have he : idx (M-d 1) (m-d 0) = idx u v ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · intro h
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right]
      omega
  simp only [he]

theorem Box.border_turn (hp : Box P m M) (ht : slice P M = 1) :
    border (turn m M P) = Polynomial.X^m := by
  ext j
  rw [border_coeff,Polynomial.coeff_X_pow]
  change entry _ _ _ = _
  by_cases hl : j ≤ m
  · rw [hp.read (Nat.sub_add_cancel hl) (Nat.add_zero M),← slice_coeff,ht,
      Polynomial.coeff_one]
    split <;> split <;> first | rfl | omega
  rw [← slice_coeff,(turn_bound _ _ _).right.slice_zero (by omega),Polynomial.coeff_zero,
    ite_eq_right (by omega)]

theorem turn_y (k m : ℕ) : turn m k ((y K)^k) = y K^m := by
  rw [show y K^k = monomial (idx 0 k) 1 by simp [monomial_pair],turn_monomial]
  simp [monomial_pair]

theorem Box.turn_eqn {J : K} [CharZero K] (hp : Box P m M) (hq : Box Q n N)
    (he : localJac m n P Q = C J*x K^i) (hc : (m:ℤ)+n-i = j+1) :
    localJac M N (turn m M P) (turn n N Q) = C (-J)*x K^((M:ℤ)+N-1).toNat*y K^j := by
  have hx := show axis 0 = dir 1 0 by funext i; fin_cases i <;> rfl
  have h₁ := hp.left
  have h₂ := hq.left
  rw [hx] at h₁ h₂
  have hj := reverse_source (L := 0) h₁ h₂ he (j := j) (by omega)
  rw [← hx] at hj
  have hu := reindex_y (w := axis 0) (m:ℤ) hp.right
  have hv := reindex_y (w := axis 0) (n:ℤ) hq.right
  have hr := hu.reindex_bracket hv 0 0 0
  simp only [zero_add,axis,zero_ne_one,ite_false,sub_zero] at hr
  change localJac M N (reindex _ _ _ _) (reindex _ _ _ _) = _
  rw [hr]
  have hs : -(y K)*jac (reindex (axis 0) m 1 P) (reindex (axis 0) n 1 Q) =
      monomial (idx j 1) (-J) := by rw [hj,monomial_pair,idx_left,idx_right,map_neg]; ring
  rw [show C (-J)*x K^((M:ℤ)+N-1).toNat*y K^j =
      reindex (axis 1) ((M:ℤ)+N) 0 (monomial (idx j 1) (-J)) by
    rw [reindex_term,wt_axis,idx_left,idx_right,Nat.cast_one]; exact mul_assoc _ _ _]
  rw [← hs]
  congr 1
  simp [weightedEuler,axis,jac]
  ring

end J2.Moment
