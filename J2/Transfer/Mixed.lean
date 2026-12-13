module

public import J2.Transfer.Divisibility
public import J2.Crossing.Branch

/-! # Denominator propagation for every rising edge -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {ω w : Weight}
  {r s M B g i j D c k : ℕ} {u v t : ℤ} {z : K}

theorem Wide.row_positive (h : Wide H) (hh : IsWeightedHomogeneous ω H t)
    (hu : 0 < ω 1) : 0 < (row H).natDegree := by
  have ht := profile_top hh (by decide : (0:Fin 2) ≠ 1) hu.ne' h.ne
  rw [profile_zero] at ht
  obtain ⟨m,hm,n,hn,hne⟩ := h
  have h₁ := ht.bound m hm
  have h₂ := ht.bound n hn
  rw [wt_axis] at h₁ h₂
  have h₃ : m 0 ≠ n 0 := fun he => hne
    (exp_ext_weight (by decide : (0:Fin 2) ≠ 1) hu.ne'
      ((wt_eq_of_mem hh hm).trans (wt_eq_of_mem hh hn).symm) he)
  omega

theorem Wide.no_full_row [CharZero K] (h : Wide H)
    (hh : IsWeightedHomogeneous (mixed u v) H t) (hv : 0 < v) (hu : v < u) (z : K) :
    (row H).rootMultiplicity z ≠ (row H).natDegree := by
  have hpos : 0 < mixed u v 1 := by rw [mixed_one]; omega
  have hn := row_ne_top hpos hh h.ne
  have hd := h.row_positive hh hpos
  intro hz
  obtain ⟨a,ha,he⟩ := full_multiplicity hn rfl hz
  have hs : z ≠ 0 := by
    intro hh'
    rw [hh',map_zero,sub_zero] at he
    have he' (m : Exponent) (hm : m ∈ H.support) : (row H).natDegree = m 0 := by
      have hc := profile_mem hh (by decide : (0:Fin 2) ≠ 1) hpos.ne' hm
      rw [profile_zero] at hc
      conv at hc => lhs; arg 1; rw [he]
      rw [Polynomial.coeff_C_mul_X_pow] at hc
      by_contra hne
      exact hc (ite_eq_right (Ne.symm hne))
    obtain ⟨m,hm,n,hn,hne⟩ := h
    exact hne (exp_ext_weight (by decide : (0:Fin 2) ≠ 1) hpos.ne'
      ((wt_eq_of_mem hh hm).trans (wt_eq_of_mem hh hn).symm) ((he' _ hm).symm.trans (he' _ hn)))
  have h₁ := coeff_second_power hs hd ha
  rw [← he] at h₁
  have h₂ : (row H).coeff (row H).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  obtain ⟨m,hm,hx⟩ := profile_hit (i := 0) h₁
  obtain ⟨n,hn',hy⟩ := profile_hit (i := 0) h₂
  have heq := (wt_eq_of_mem hh hm).trans (wt_eq_of_mem hh hn').symm
  rw [wt_mixed,wt_mixed,show (n 0:ℤ) = m 0+1 by omega,mul_add,mul_one] at heq
  have hh₁ : (m 1:ℤ) < n 1 := lt_of_mul_lt_mul_left (by omega) (by omega : 0 ≤ u)
  have := mul_le_mul_of_nonneg_left (show (m 1:ℤ)+1 ≤ n 1 by omega) (by omega : 0 ≤ u)
  rw [mul_add,mul_one] at this
  omega

theorem Rising.transfer [CharZero K] (h : Rising P r M B u v)
    (hk : MinBad P Q) (hr : 0 < r)
    (hm : B < M) (hd : 0 < u*B-v*M) :
    Transfer (mixed u v) P (r*(u*B-v*M)) := by
  have hu := slope_lt h.vp hm hd
  have hh := homogeneous_face (mixed u v) (r*(u*B-v*M)) P
  have he := mixed_right_mem hh h.vp h.height (mixed_scaled r M B u v)
  have h₁ : 0 < mixed u v 1 := by rw [mixed_one]; exact h.up
  refine ⟨⟨h.top,mul_pos (Nat.cast_pos.mpr hr) hd,by rw [mixed_zero,mixed_one]; omega,
    ?_,_,he,by simpa using Nat.mul_lt_mul_of_pos_left hm hr⟩,h₁,
    h.wide.row_positive hh h₁,h.wide.no_full_row hh h.vp hu⟩
  intro w a hw hp
  by_cases hx : 0 < w 0
  · exact hx.trans_le (hk.keller.axis_le hk.bad hp 0 hx)
  have hy : 0 < w 1 := by
    have he := (hw.resolve_right (fun hh => hx hh.1)).det
    rw [mixed_zero,mixed_one,neg_mul,sub_neg_eq_add] at he
    by_contra! hn
    exact he.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h.up.le (le_of_not_gt hx))
      (mul_nonpos_of_nonneg_of_nonpos h.vp.le hn))
  exact hy.trans_le (hk.keller.axis_le hk.bad hp 1 hy)

theorem EdgeData.cast_weight (h : EdgeData g M B i j D c k) :
    (D:ℤ) = i*(B:ℤ)-j*(M:ℤ) := by
  have hle : j*M ≤ i*B := by have := h.dp; have := h.weight; omega
  rw [h.weight,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul]

theorem EdgeData.cast_sum (h : EdgeData g M B i j D c k) :
    mixed i j 0 + mixed i j 1 = (c:ℤ) := by
  rw [mixed_zero,mixed_one,h.sum,Nat.cast_sub h.slope.le]; omega

theorem Branch.transfer [CharZero K] (h : Branch P Q H z g r s M B i j D c k) :
    Transfer (mixed i j) P (↑(r*D:ℕ)) := by
  rw [Nat.cast_mul,h.edge.cast_weight]
  exact h.crossing.toRising.transfer h.minimal h.degrees.left_pos h.edge.above
    (by rw [← h.edge.cast_weight]; exact Nat.cast_pos.mpr h.edge.dp)

end J2
