module

public import J2.Transfer.Arc
public import J2.Residue.Regular
public import J2.Approx.Weight
public import J2.Residue.Directional
public import J2.Coefficients.Translation

/-! # Exchanging a weighted bound and divisibility under a chart change -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q U V : Plane K} {v w : Weight} {r : ℤ} {m d : ℕ}
  {i : Fin 2} {p : Polynomial K}

theorem reindex_subst_term (hu : Bound w U (v 0)) (hv : Bound w V (v 1))
    {e : Exponent} (he : wt v e ≤ r) (c : K) (i : Fin 2) :
    reindex w r i (subst U V (monomial e c)) =
      C c * (x K ^ (r-wt v e).toNat *
        (reindex w (v 0) i U ^ e 0 * reindex w (v 1) i V ^ e 1)) := by
  rw [monomial_pair,map_mul (subst U V),map_mul (subst U V),map_pow (subst U V),map_pow (subst U V),subst_C,subst_x,subst_y,reindex_C_mul]
  rw [wt_pair] at he ⊢
  rw [((hu.pow (e 0)).mul (hv.pow (e 1))).reindex_raise he, (hu.pow _).reindex_mul (hv.pow _),
    hu.reindex_pow,hv.reindex_pow]

theorem Bound.reindex_subst (h : Bound v P r) (hu : Bound w U (v 0)) (hv : Bound w V (v 1))
    (ht : reindex w (v 0) i U = 1) :
    reindex w r i (J2.subst U V P) =
      J2.subst (x K) (reindex w (v 1) i V) (reindex v r 1 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [reindex_subst_term hu hv (h _ he),ht,one_pow,one_mul,reindex_term,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y]

theorem reverse_translate (hd : p.natDegree < d) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      reindex (axis 0) d 1 (x K^d*y K+along p) = y K+along u := by
  obtain ⟨u,hu⟩ := (reindex_y (w := axis 0) d (along_bound p)).of_along
  refine ⟨u,?_,?_⟩
  · have hz : border (reindex (axis 0) d 1 (along p)) = 0 := by
      ext j
      rw [border_coeff,Polynomial.coeff_zero]
      by_contra hn
      obtain ⟨e,he,hh⟩ := reindex_hit (mem_support_iff.mpr hn)
      have hl' := along_degree (show p.natDegree ≤ p.natDegree from le_rfl) 0 _ he
      rw [wt_dir] at hl'
      rw [wt_axis,idx_eq_iff] at hh
      omega
    rw [hu,border_along] at hz
    exact Polynomial.C_eq_zero.mp hz
  · rw [map_add,hu,show x K^d*y K = monomial (idx d 1) 1 by simp [monomial_pair],
      reindex_term,wt_axis,idx_left,idx_right]
    simp

theorem Bound.swap_fixed {u : Polynomial K} (h : Bound (dir 1 d) P r) (hd : p.natDegree < d)
    (hv : x K^m ∣ J2.subst (x K) (x K^d*y K+along p) P)
    (he : reindex (axis 0) d 1 (x K^d*y K+along p) = y K+along u) :
    Bound (axis 0) (J2.translateY u (reindex (dir 1 d) r 1 P)) (r-m) := by
  have hx : Bound (axis 0) (x K) ((dir 1 d) 0) := bound_x K _
  have hy : Bound (axis 0) (x K^d*y K+along p) ((dir 1 d) 1) := by
    apply Bound.add
    · exact (((bound_x K (axis 0)).pow d).mul (bound_y K _)).mono (by simp [axis])
    · rw [show axis 0 = dir 1 0 by funext i; fin_cases i <;> rfl]
      exact along_degree hd.le _
  have hw := h.reindex_subst hx hy (i := 1) (by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp)
  rw [dir_one,he] at hw
  rw [J2.translateY,← hw]
  intro e he
  obtain ⟨v,hv',rfl⟩ := reindex_hit he
  have hm := x_order_le hv hv'
  have hv'' := h.subst hx hy _ hv'
  rw [wt_axis] at hv''
  rw [wt_axis,idx_left,wt_axis]
  omega

theorem Bound.swap (h : Bound (dir 1 d) P r) (hd : p.natDegree < d)
    (hv : x K^m ∣ J2.subst (x K) (x K^d*y K+along p) P) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (J2.translateY u (reindex (dir 1 d) r 1 P)) (r-m) := by
  obtain ⟨u,hu,he⟩ := reverse_translate hd
  exact ⟨u,hu,h.swap_fixed hd hv he⟩

theorem truncate_shift (hd : 0 < d)
    (hv : x K^m ∣ subst (x K) (x K^d*y K+along p) P) :
    ∃ q : Polynomial K, q.natDegree < d ∧ x K^m ∣ subst (x K) (x K^d*y K+along q) P := by
  let q := p %ₘ Polynomial.X^d
  let u := p /ₘ Polynomial.X^d
  have hh : (Polynomial.X:Polynomial K)^d ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_one] at this
    omega
  have he : q+Polynomial.X^d*u = p := Polynomial.modByMonic_add_div p _
  refine ⟨q,by simpa [q] using Polynomial.natDegree_modByMonic_lt p (Polynomial.monic_X_pow d) hh,?_⟩
  have h := map_dvd (subst (x K) (y K-along u)) hv
  rw [map_pow,subst_x,subst_subst,subst_x,map_add,map_mul,map_pow,subst_x,
    subst_y,subst_along,← he,map_add,map_mul,map_pow,along_X] at h
  rwa [show x K^d*(y K-along u)+(along q+x K^d*along u) = x K^d*y K+along q by ring] at h

end J2
