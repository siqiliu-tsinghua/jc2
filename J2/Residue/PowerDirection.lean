module

public import J2.Residue.WeightedDirection
public import J2.Residue.Polynomial

/-! # Directional pole bounds for powers of the numerator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {m i j p E F : ℕ} {a b d r c : ℤ}
  {A W : Polynomial K}

theorem Fraction.power_direction [CharZero K] [IsAlgClosed K] (h : Fraction P (Q^p) m A R) (hpow : 0 < p)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r P).rootMultiplicity z = k ∧
      r-a*E ≤ (r-a*E+d+a*↑(F*p:ℕ)-i*a-((m:ℤ)-1)*b)*k := by
  rw [← one_mul (Q^p)] at h
  obtain ⟨s,U,hF,hq,hR,h'⟩ := h.dir_product_at (a*F) hA hw (t := 0)
    (by simpa only [map_one] using bound_C (dir a b) (1:K)) hpow
  rw [show reindex (dir a b) 0 1 (1:Plane K) = 1 by
    simpa only [map_one,Int.toNat_zero,pow_zero,mul_one] using reindex_C (dir a b) 0 1 (1:K),
    one_mul] at h'
  rw [zero_add] at hR h'
  have h₁ := hj.dir_change hc hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+p*s-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+p*s-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨B,W,l,N,hw',hl,hi,hv⟩ := h'.nonzero_piece (reindex_y _ hp) hm h₂
    (h₃.symm ▸ hr) (r-a*E).toNat
  obtain ⟨z,k,U',V,hk,hm',hz,hw'',hbr,hv'⟩ := hw'.pole hm (by omega : l < N) hv
  have h₄ := hw''.power_weight hk hbr hi hv' ((h₁.power p).centered z)
    (less_count (by omega) hm')
  have ht := h₄.trans (mul_le_mul_of_nonneg_right
    (show (↑(r-a*E).toNat:ℤ)+l-↑((s-a*F).toNat*p:ℕ) ≤
      ↑(r-a*E).toNat+u-↑((s-a*F).toNat*p:ℕ) by omega) (Int.natCast_nonneg _))
  rw [hw.border_reindex] at hz
  rw [Nat.cast_mul,Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu,
    Nat.cast_sub hm,Nat.cast_one] at ht
  refine ⟨z,k,hk,hm',hz,?_⟩
  convert ht using 2
  push_cast
  ring

theorem Poly.power_direction [CharZero K] [IsAlgClosed K] (h : Poly P (Q^p) m W) (hpow : 0 < p) (hm : 0 < m)
    (hw : Bound (dir a b) P r) (ha : 0 < a)
    (he : ((slice P m).natDegree:ℤ)*a+m*b = r) (hn : W ≠ 0)
    (hj : Source P Q E F c) (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E)
    (hg : (b-a*c)*m ≤ r-a*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r P).rootMultiplicity z = k ∧
      r-a*E ≤ (b+a*(↑(F*p:ℕ)-(E:ℤ)-W.natDegree))*k := by
  obtain ⟨A,R,hA,hr,hR⟩ := h.data
  have h₀ : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  have h₁ : slice R (m-1) ≠ 0 := by rw [hR]; exact mul_ne_zero (mul_ne_zero h₀ h.nonzero) hn
  have h₂ : Bound (dir a b) (along A) (A.natDegree*a) := by
    intro d hd
    have ht := along_bound _ _ hd
    rw [wt_axis] at ht
    have hc : (slice (along A) (d 1)).coeff (d 0) ≠ 0 := by
      rw [slice_coeff,entry,idx_eta]
      exact MvPolynomial.mem_support_iff.mp hd
    rw [slice_along,ite_eq_left (by omega)] at hc
    rw [wt_dir,show d 1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_natDegree_of_ne_zero hc) ha.le
  obtain ⟨z,k,hk,hle,hz,ht⟩ := hr.power_direction hpow h.height hm hw ha.ne' he
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h.nonzero) h₂
    (i := (slice R (m-1)).natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h₁)
    hj hc hE hg
  rw [hR,natDegree_mul (mul_ne_zero h₀ h.nonzero) hn,natDegree_mul h₀ h.nonzero,
    Nat.cast_add,Nat.cast_add] at ht
  refine ⟨z,k,hk,hle,hz,?_⟩
  convert ht using 2
  linear_combination he

end J2.Residue
