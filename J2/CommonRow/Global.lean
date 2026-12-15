module

public import J2.CommonRow.Crossing
public import J2.Residue.PowerEquality
public import J2.Residue.Directional

/-! # Polynomial representatives common to the horizontal and mixed faces -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s A B D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ} {w : Weight}

/-- Setting the level to zero gives the polynomial in the two original
coordinates whose weighted charts are all the corrected differences. -/
theorem Expansion.global (hf : Expansion r s F) (hp : Bound w P ↑(r*D:ℕ))
    (hq : Bound w Q ↑(s*D:ℕ)) (v : Fin 2) :
    Bound w (F 0 P Q) ↑(r*s*D:ℕ) ∧
    reindex w ↑(r*s*D:ℕ) v (F 0 P Q) =
      F D (reindex w ↑(r*D:ℕ) v P) (reindex w ↑(s*D:ℕ) v Q) := by
  induction hf with
  | base =>
    have hr : (↑(r*s*D:ℕ):ℤ) = r*↑(s*D:ℕ) := by push_cast; ring
    have hs : (↑(r*s*D:ℕ):ℤ) = s*↑(r*D:ℕ) := by push_cast; ring
    constructor
    · exact (hr.symm ▸ hq.pow r : Bound w (Q^r) ↑(r*s*D:ℕ)).sub (hs.symm ▸ hp.pow s)
    rw [map_sub,hr,hq.reindex_pow,← hr,hs,hp.reindex_pow]
  | @sub F a b k _ _ hk α ih =>
    have he : (↑(r*s*D:ℕ):ℤ) = ↑(k*D:ℕ)+(a*↑(r*D:ℕ)+b*↑(s*D:ℕ)) := by
      have hh : (k:ℤ)+a*r+b*s = r*s := by exact_mod_cast hk
      push_cast
      linear_combination -D*hh
    have hc := (bound_C w α).mono (Int.natCast_nonneg (k*D))
    have ht := (hp.pow a).mul (hq.pow b)
    simp only [mul_zero,pow_zero,one_mul]
    constructor
    · apply ih.1.sub
      rw [he]
      exact hc.mul ht
    rw [map_sub,ih.2,he,hc.reindex_mul ht,(hp.pow a).reindex_mul (hq.pow b),
      hp.reindex_pow,hq.reindex_pow,reindex_C,Int.toNat_natCast,mul_assoc]

theorem axis_entry (hp : Bound (axis 1) P D) (he : i+j = D) (a : ℕ) :
    entry (reindex (axis 1) D 0 P) i a = entry P a j := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hh := hp v hv
  rw [wt_axis] at hh
  rw [reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_axis]
  have h : idx (↑D-↑(v 1):ℤ).toNat (v 0) = idx i a ↔ v = idx a j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨hi,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    rintro rfl
    simp only [idx_left,idx_right,and_true]
    omega
  simp only [h]

/-- The highest exponent on one chart cannot pass the lowest exponent
on the adjoining chart. These inequalities do not use the source law. -/
theorem compare_axes (hp : Bound (axis 1) T H) (hq : Bound (mixed u 1) T d)
    (e : First (reindex (axis 1) H 0 T) i g)
    (v : First (columnAt u d T) j h) :
    i+h.natDegree ≤ H ∧ j+u*(H-i) ≤ d+g.rootMultiplicity 0 := by
  constructor
  · have hn := (v.entry h.natDegree).trans_ne (coeff_natDegree (p := h) ▸
      leadingCoeff_ne_zero.mpr v.ne)
    obtain ⟨m,hm,he⟩ := reindex_hit (w := mixed u 1) (R := d) (i := 1)
      (P := T) (m := idx j h.natDegree) (MvPolynomial.mem_support_iff.mpr hn)
    have hv := hp m hm
    rw [wt_axis] at hv
    have hm' : entry T (m 0) (m 1) ≠ 0 := by
      rw [entry,show idx (m 0) (m 1) = m from exp_ext (idx_left ..) (idx_right ..)]
      exact MvPolynomial.mem_support_iff.mp hm
    have hi := e.min (k := m 0) (by
      rwa [axis_entry hp (Nat.sub_add_cancel (show m 1 ≤ H by omega))])
    rw [idx_eq_iff] at he
    omega
  have hn := (e.entry g.natTrailingDegree).trans_ne (coeff_natTrailingDegree_ne_zero.mpr e.ne)
  obtain ⟨m,hm,he⟩ := reindex_hit (w := axis 1) (R := H) (i := 0)
    (P := T) (m := idx i g.natTrailingDegree) (MvPolynomial.mem_support_iff.mpr hn)
  have hv := hp m hm
  rw [wt_axis] at hv
  rw [idx_eq_iff,wt_axis] at he
  have hu := hq m hm
  rw [wt_mixed,one_mul] at hu
  have hm' : entry T (m 0) (m 1) ≠ 0 := by
    rw [entry,show idx (m 0) (m 1) = m from exp_ext (idx_left ..) (idx_right ..)]
    exact MvPolynomial.mem_support_iff.mp hm
  have hx : mixed u 1 = dir (-1) u := by
    ext v
    fin_cases v <;> simp
  unfold columnAt at v
  rw [hx] at hq v
  have hi := v.min (j := d+m 0-u*m 1) (k := m 1) (by
    rw [hq.dir_entry (i := m 0) (by decide) (by
      rw [mul_neg_one,mul_comm (m 1:ℤ)]
      omega)]
    exact hm')
  rw [row_order_zero,he.2,show H-i = m 1 by omega]
  omega

/-- A full-height integral edge sees exactly the same ratio as the
horizontal row whenever its own source is reached earlier. -/
theorem compare_global {M N : ℕ}
    (hn : H*d = D*t) (hw : M+d = u*D)
    (ha : i+h.natDegree ≤ H) (hb : j+u*(H-i) ≤ t+g.rootMultiplicity 0)
    (hr : D*N < n*d) (hv : j ≤ N)
    (ho : i < n → D*g.rootMultiplicity 0+i*M = H*M)
    (he : d*h.natDegree+j*D = t*D) : i < n ∧ i*d = D*j := by
  have hi : i*d ≤ D*j := by
    linear_combination d*ha + hn - he
  have hl : i < n := lt_of_mul_lt_mul_right
    (hi.trans_lt ((Nat.mul_le_mul_left D hv).trans_lt hr)) (Nat.zero_le d)
  refine ⟨hl,hi.antisymm ?_⟩
  rw [Nat.mul_sub] at hb
  have hh := Nat.mul_le_mul_left u (Nat.le_of_add_right_le ha)
  have hu : j+u*H ≤ t+g.rootMultiplicity 0+u*i := by omega
  linear_combination D*hu + ho hl - hn + H*hw - i*hw

end J2.CommonRow
