module

public import J2.MomentOrder.Lower

/-! # Decay at infinity of the first nonzero rational moment -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B R S : Plane K} {A : K[X]}
    {m d p i j N E F : ℕ} {b r s : ℤ}
variable [CharZero K] [IsAlgClosed K]

theorem signed_place {a t c : ℤ} (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : a ≠ 0) (hw : Bound (dir a b) P r)
    (hA : Bound (dir a b) (along A) t) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    ∃ (z : K) (k q : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r P).rootMultiplicity z = k ∧
      q ≤ d ∧ (d+1)*k ≤ (q+1)*m ∧
      ((q:ℤ)+1)*(r-a*E) ≤ (r-a*E+t+d*b+a*F-i*a-((m:ℤ)-1)*b)*k := by
  have hy := (bound_y K (dir a b)).pow d
  have hv : Fraction P (y K^d*Q^1) m A R := by rwa [pow_one]
  obtain ⟨s,U,hF,hq,hR,h'⟩ := hv.dir_product_at (a*F) hA hw hy (by decide)
  rw [reindex_ypow,pow_one,Nat.cast_one,one_mul,dir_one] at h'
  rw [Nat.cast_one,one_mul,dir_one] at hR
  have h₁ := hj.dir_change hc hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (t+(d*b+s)-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = t+(d*b+s)-(i:ℤ)*a-(m-1:ℕ)*b :=
    Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨z,k,q,hk,hkm,hz,hqd,hprop,ht⟩ :=
    coefficient_place h' (lower hb hm ha hw hq) (reindex_y _ hp) hm h₂ (h₃.trans_ne hr) h₁
      (by rw [Int.toNat_of_nonneg hE]; exact hg)
  rw [hw.border_reindex] at hz
  refine ⟨z,k,q,hk,hkm,hz,hqd,hprop,?_⟩
  rw [Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu,Nat.cast_sub hm,
    Nat.cast_one] at ht
  linear_combination ht

theorem signed_direction {a t c : ℤ} (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : a ≠ 0) (hw : Bound (dir a b) P r)
    (hA : Bound (dir a b) (along A) t) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    ((d:ℤ)+1)*(r-a*E) ≤ (r-a*E+t+d*b+a*F-i*a-((m:ℤ)-1)*b)*m := by
  obtain ⟨_,_,_,hk,_,_,_,he',hh⟩ := signed_place h hb hp hm ha hw hA he hn hr hj hc hE hg
  exact whole hk he' hE hh

theorem direction {c : ℤ} (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir 1 b) P r)
    (he : (j:ℤ)+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-E) (hg : (b-c)*m ≤ r-E) :
    ((d:ℤ)+1)*(r-E) ≤ (r-E+A.natDegree+d*b+F-i-((m:ℤ)-1)*b)*m := by
  simpa using signed_direction h hb hp hm (by decide : (1:ℤ) ≠ 0) hw
    (along_degree le_rfl b) (by simpa using he) hn hr hj hc (by simpa using hE)
    (by simpa using hg)

/-- The first possibly nonzero rational moment of a Keller pair has
at least d+1 times the usual decay at infinity. -/
theorem infinity {k b : ℕ} (h : Fraction P (y K^d*Q) m A R) (hz : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice P m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 b) P ((slice P m).natDegree+(m:ℤ)*b))
    (hk : 0 < k) (hd : k*m ≤ (slice P m).natDegree) :
    (slice R (m-1)).natDegree + (d+1)*k ≤ (A*slice P m).natDegree := by
  have hl := (Nat.le_mul_of_pos_left m hk).trans hd
  have ht' := direction h hz hp hm hb (j := (slice P m).natDegree) rfl
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (i := (slice R (m-1)).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity)
    (by simp; rw [add_mul,one_mul,mul_comm (b:ℤ)]; omega)
  rw [natDegree_mul ha ht]
  have h₂ : (k:ℤ)*m ≤ (slice P m).natDegree := by exact_mod_cast hd
  have hv : ((slice R (m-1)).natDegree+((d:ℤ)+1)*k)*m ≤
      ((A.natDegree:ℤ)+(slice P m).natDegree)*m := by
    push_cast at ht'
    linear_combination ht' + ((d:ℤ)+1)*h₂
  exact_mod_cast le_of_mul_le_mul_right hv (Int.natCast_pos.mpr hm)

end J2.MomentOrder
