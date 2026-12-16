module

public import J2.MomentOrder.Finite
public import J2.PowerTrace.Direction

/-! # Directional orders for the first surviving moment of a rational power -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue Moment MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {m n p w i j E F : ℕ} {a b d r c : ℤ} {A : Polynomial K} {z : K}

private theorem estimate
    (h : Fraction P (y K^w*Q) m A R) (hb : Below P Q m w)
    (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hr : entry R i (m-1) ≠ 0)
    (hj : Ratio P Q E F c) (hc : c*m ≤ E) :
    ∃ (z : K) (k q : ℕ), 0 < k ∧ k ≤ m ∧ (border P).rootMultiplicity z = k ∧
      q ≤ w ∧ (w+1)*k ≤ (q+1)*m ∧ ((q:ℤ)+1)*E ≤ ((E:ℤ)+i-F)*k := by
  obtain ⟨B,W,j,N,hg,hj',hi,hn⟩ := h.nonzero_piece hp hm ht hr E
  obtain ⟨z,k,l,q,D,S,hk,hkm,hz,hl,hq,he,hS,hD,hZ,hv⟩ :=
    pick hg hm (by omega) (initial hb hm hp ht hg (by omega)) hn
  refine ⟨z,k,q,hk,hkm,hz,hq,he,?_⟩
  by_contra! hh
  exact hv (centered hS hD hk (hj.centered z) (less_count hc hkm)
    (by omega) ((mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)).trans_lt hh) hZ)

/-- The first nonvanishing weighted residue of a rational power satisfies the
same estimate as a first power, including the extra factor from the weight. -/
theorem direction (h : Fraction (P^n) (y K^w*Q^p) m A R) (hpow : 0 < p) (hnp : 0 < n)
    (hb : Below (P^n) (Q^p) m w)
    (hp : Bound (axis 1) (P^n) m) (hm : 0 < m) (hw : Bound (dir a b) (P^n) r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice (P^n) m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*↑(n*E:ℕ)) (hg : (b-a*c)*m ≤ r-a*↑(n*E:ℕ)) :
    ((w:ℤ)+1)*(r-a*↑(n*E:ℕ)) ≤
      (r-a*↑(n*E:ℕ)+d+w*b+a*↑(F*p:ℕ)-i*a-((m:ℤ)-1)*b)*m := by
  have hy := (bound_y K (dir a b)).pow w
  obtain ⟨s,U,hF,hq,hR,h'⟩ := h.dir_product_at (a*F) hA hw hy hpow
  rw [reindex_ypow,dir_one] at h'
  rw [dir_one] at hR
  have ht : Top (dir a b) (P^n) r := by
    rw [slice_coeff] at hn
    exact top_of_mem hw (MvPolynomial.mem_support_iff.mpr hn) (by rw [wt_dir,idx_left,idx_right]; exact he)
  have hnP : P ≠ 0 := fun h₀ => ht.nonzero (by rw [h₀,zero_pow hnp.ne'])
  obtain ⟨D,hD⟩ := top_exists (dir a b) hnP
  have h₁ : Ratio (reindex (dir a b) r 1 (P^n))
      (reindex (dir a b) s 1 Q ^ p) (r-a*↑(n*E:ℕ)).toNat ((s-a*F).toNat*p) (b-a*c) := by
    have hh : r-a*↑(n*E:ℕ) = n*(D-a*E) := by
      rw [ht.unique (hD.pow n)]
      push_cast
      ring
    rw [hh] at hE ⊢
    have he' : 0 ≤ D-a*E := nonneg_of_mul_nonneg_right hE (Int.natCast_pos.mpr hnp)
    rw [ht.unique (hD.pow n),hD.bound.reindex_pow,show ((n:ℤ)*(D-a*E)).toNat =
      n*(D-a*E).toNat by
        apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_mul,Int.toNat_of_nonneg hE,Int.toNat_of_nonneg he']]
    have h₀ : Order (reindex (dir a b) D 1 P) (reindex (dir a b) s 1 Q)
        (D-a*E).toNat (s-a*F).toNat (b-a*c) := by
      obtain ⟨u,hu⟩ := hj.dir_change hc hD.bound hq he' (sub_nonneg.mpr hF)
      rw [Order,hu]
      exact dvd_mul_left _ _
    exact (h₀.power p).denominator hnp
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+(w*b+p*s)-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+(w*b+p*s)-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  have hb' : Below (reindex (dir a b) r 1 (P^n)) (reindex (dir a b) s 1 Q ^ p) m w := by
    rw [← hq.reindex_pow]
    exact lower hb hm ha hw (hq.pow p)
  obtain ⟨_,_,_,hk,_,_,_,he',hl⟩ := estimate h' hb' (reindex_y _ hp) hm h₂
    (h₃.trans_ne hr) h₁ (by rw [Int.toNat_of_nonneg hE]; exact hg)
  have hx := whole hk he' (Int.natCast_nonneg _) hl
  rw [Nat.cast_mul (α := ℤ) _ p,Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu,
    Nat.cast_sub hm,Nat.cast_one] at hx
  convert hx using 2
  push_cast
  ring

theorem infinity (h : Fraction (P^n) (y K^w*Q^p) m A R) (hq : 0 < p) (hn : 0 < n)
    (hb : Below (P^n) (Q^p) m w) (hp : Bound (axis 1) (P^n) m) (hm : 0 < m)
    (ha : A ≠ 0) (ht : slice (P^n) m ≠ 0) (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hw : Bound (dir 1 1) (P^n) ((slice (P^n) m).natDegree+(m:ℤ)))
    (hd : m ≤ (slice (P^n) m).natDegree) :
    (slice R (m-1)).natDegree*m+(w+1)*(slice (P^n) m).natDegree ≤
      (A*slice (P^n) m).natDegree*m := by
  have h' := direction h hq hn hb hp hm hw (by decide)
    (j := (slice (P^n) m).natDegree) (by ring)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (along_degree le_rfl 1) (i := (slice R (m-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity) (by norm_num; omega)
  rw [natDegree_mul ha ht]
  norm_num at h'
  zify
  linear_combination h'

theorem finite (h : Fraction (P^n) (y K^w*Q^p) m A R) (hq : 0 < p) (hn : 0 < n)
    (hb : Below (P^n) (Q^p) m w) (hp : Bound (axis 1) (P^n) m) (hj : Keller P Q)
    (ha : A*slice (P^n) m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hz : (slice (P^n) m).rootMultiplicity z < m) :
    (A*slice (P^n) m).rootMultiplicity z*m ≤ (slice R (m-1)).rootMultiplicity z*m+
      (w+1)*(slice (P^n) m).rootMultiplicity z := by
  have h' := h.translate z
  simp only [map_mul,map_pow,show translateX z (y K) = y K from subst_y _ _] at h'
  have hJ := jac_source ((translateX_keller z).comp hj)
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hle : (m:ℤ) ≤ m*m := le_mul_of_one_le_right (by omega) (by omega)
  have hp' := hp.translateX_y z
  have hw' := hp.finite hz
  have h₀ := coeff _ _ (right_ne_zero_of_mul ha)
  have hb' : Below ((translateX z P)^n) ((translateX z Q)^p) m w := by
    rw [← map_pow,← map_pow]; exact below_translate hb z
  rw [map_pow] at hp' hw' h₀
  have ht := direction h' hq hn hb' hp' (by omega) hw' (by decide)
    (by ring) h₀ (along_finite A z m) (coeff _ _ hr)
    hJ (by decide) (by simp; omega) (by norm_num; rw [sub_mul,one_mul]; omega)
  rw [rootMultiplicity_mul ha]
  norm_num at ht
  zify
  linear_combination ht

end J2.RatioMoment
