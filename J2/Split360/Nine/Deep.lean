module

public import J2.Split360.Nine.Approx

/-! # Low rows of a light cluster before translation -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem deep_top (hp : Bound (inward 3 1) P (-(18:ℤ))) :
    Bound (blend (axis 0) (-axis 1) 3 1) (topY 6 P) 0 := by
  intro d hd
  have hn := MvPolynomial.mem_support_iff.mp hd
  rw [topY,P.as_sum,map_sum,MvPolynomial.coeff_sum] at hn
  obtain ⟨l,hl,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have ht := hp l hl
  rw [wt_inward] at ht
  rw [reindex_monomial,MvPolynomial.coeff_monomial,wt_axis] at he
  split at he
  · subst d
    rw [wt_blend,wt_neg,wt_axis,wt_axis,idx_left,idx_right]
    omega
  · contradiction

theorem deep_projection (h : Bound (inward 3 1) P (-(18:ℤ))) (hr : MonicY R k)
    (he : ∀ j : ℕ, j ≤ k → slice R j=term m 6 P (k-j)) :
    Bound (inward 3 1) R (-(3:ℤ)*k) := by
  intro d hd
  rw [wt_inward]
  have hj := hr.bound _ hd
  rw [wt_axis] at hj
  have hn : entry (root m (topY 6 P) 18) (k-d 1) (d 0) ≠ 0 := by
    rw [← coeffX_coeff,← term,← he _ (by omega),slice_coeff,entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  have ht := root_bound (deep_top h) m 18 _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_blend,wt_neg,wt_axis,wt_axis,idx_left,idx_right] at ht
  omega

theorem deep_monic (h : Bound (inward 3 1) R (-(3:ℤ)*k)) (hr : MonicY R k) :
    border R=X^k := by
  ext i
  rw [coeff_X_pow]
  rcases lt_trichotomy k i with ht|ht|ht
  · rw [ite_eq_right ht.ne.symm,coeff_eq_zero_of_natDegree_lt (by rw [hr.border_degree];exact ht)]
  · subst i
    rw [ite_eq_left rfl,hr.border_top]
  rw [ite_eq_right ht.ne,border_coeff]
  by_contra hn
  have hs := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hs
  omega

theorem deep_remainder (hp : Bound (inward 3 1) P (-(18:ℤ)))
    (hr : Bound (inward 3 1) R (-(3:ℤ)*k)) (ht : Approx m 6 k P R) :
    x K^(3*(k+1)) ∣ P-R^m := by
  have hx : Bound (inward 3 1) (R^m) (-(18:ℤ)) := by
    convert hr.pow m using 1
    have he : (↑m:ℤ)*k=6 := by exact_mod_cast ht.size
    linear_combination 3*he
  apply x_pow_dvd
  intro d hd
  have hh := (hp.sub hx) _ hd
  have hs := ht.rem _ hd
  have := ht.range
  rw [wt_inward] at hh
  rw [wt_axis] at hs
  omega

theorem deep_approx [CharZero K] (hp : Bound (inward 3 1) P (-(18:ℤ)))
    (h : MonicY P 6) (hm : 0<m) (hs : m*k=6) (hk : k≤2) :
    ∃ R, MonicY R k ∧ border R=X^k ∧ x K^(3*(k+1)) ∣ P-R^m := by
  obtain ⟨R,g,he⟩ := approximate h hm hs (by omega) (by omega)
  have hr := deep_projection hp g.target he
  exact ⟨R,g.target,deep_monic hr g.target,deep_remainder hp hr g⟩

end J2.Split360.Nine
