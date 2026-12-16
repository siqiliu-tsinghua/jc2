module

public import J2.PowerTrace.Power
public import J2.Residue.RationalWeight
public import J2.Coefficients.Shift

/-! # Directional pole bounds for fractions with powers in both slots -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {m n p i j E F : ℕ} {a b d r c : ℤ} {A : Polynomial K} {z : K}

theorem Fraction.ratio_direction (h : Fraction (P^n) (Q^p) m A R) (hpow : 0 < p) (hnp : 0 < n)
    (hp : Bound (axis 1) (P^n) m) (hm : 0 < m) (hw : Bound (dir a b) (P^n) r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice (P^n) m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*↑(n*E:ℕ)) (hg : (b-a*c)*m ≤ r-a*↑(n*E:ℕ)) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r (P^n)).rootMultiplicity z = k ∧
      r-a*↑(n*E:ℕ) ≤ (r-a*↑(n*E:ℕ)+d+a*↑(F*p:ℕ)-i*a-((m:ℤ)-1)*b)*k := by
  rw [← one_mul (Q^p)] at h
  obtain ⟨s,U,hF,hq,hR,h'⟩ := h.dir_product_at (a*F) hA hw (t := 0)
    (by simpa only [map_one] using bound_C (dir a b) (1:K)) hpow
  rw [show reindex (dir a b) 0 1 (1:Plane K) = 1 by
    simpa only [map_one,Int.toNat_zero,pow_zero,mul_one] using reindex_C (dir a b) 0 1 (1:K),
    one_mul] at h'
  rw [zero_add] at hR h'
  have ht : Top (dir a b) (P^n) r := by
    rw [slice_coeff] at hn
    exact top_of_mem hw (MvPolynomial.mem_support_iff.mpr hn) (by rw [wt_dir,idx_left,idx_right]; exact he)
  have hnP : P ≠ 0 := fun h₀ => ht.nonzero (by rw [h₀,zero_pow hnp.ne'])
  obtain ⟨D,hD⟩ := top_exists (dir a b) hnP
  have h₁ : RationalSource (reindex (dir a b) r 1 (P^n))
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
    exact ((hj.dir_change hc hD.bound hq he' (sub_nonneg.mpr hF)).power p).denominator hnp
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+p*s-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+p*s-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨B,W,l,N,hw',hl,hi,hv⟩ := h'.nonzero_piece (reindex_y _ hp) hm h₂
    (h₃.symm ▸ hr) (r-a*↑(n*E:ℕ)).toNat
  obtain ⟨z,k,U',V,hk,hm',hz,hw'',hbr,hv'⟩ := hw'.pole hm (by omega : l < N) hv
  have h₄ := hw''.rational_weight hk hbr hi hv' (h₁.centered z)
    (less_count (by omega) hm')
  have ht := h₄.trans (mul_le_mul_of_nonneg_right
    (show (↑(r-a*↑(n*E:ℕ)).toNat:ℤ)+l-↑((s-a*F).toNat*p:ℕ) ≤
      ↑(r-a*↑(n*E:ℕ)).toNat+u-↑((s-a*F).toNat*p:ℕ) by omega) (Int.natCast_nonneg _))
  rw [hw.border_reindex] at hz
  rw [Nat.cast_mul (α := ℤ) _ p,Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu,
    Nat.cast_sub hm,Nat.cast_one] at ht
  refine ⟨z,k,hk,hm',hz,?_⟩
  convert ht using 2
  push_cast
  ring

theorem Fraction.estimate_ratio (h : Fraction (P^n) (Q^p) m A R) (hpow : 0 < p) (hnp : 0 < n)
    (hp : Bound (axis 1) (P^n) m) (hm : 0 < m) (hw : Bound (dir a b) (P^n) r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice (P^n) m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*↑(n*E:ℕ)) (hg : (b-a*c)*m ≤ r-a*↑(n*E:ℕ)) :
    r-a*↑(n*E:ℕ) ≤ (r-a*↑(n*E:ℕ)+d+a*↑(F*p:ℕ)-i*a-((m:ℤ)-1)*b)*m := by
  obtain ⟨_,_,hk,hle,_,hZ⟩ := h.ratio_direction hpow hnp hp hm hw ha he hn hA hr hj hc hE hg
  exact hZ.trans (mul_le_mul_of_nonneg_left (by omega)
    (nonneg_of_mul_nonneg_left (hE.trans hZ) (by omega)))

theorem Fraction.infinity_ratio {k b : ℕ} (h : Fraction (P^n) (Q^p) m A R) (hpow : 0 < p) (hnp : 0 < n)
    (hp : Bound (axis 1) (P^n) m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice (P^n) m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 b) (P^n) ((slice (P^n) m).natDegree+(m:ℤ)*b))
    (hk : 0 < k) (hd : k*m ≤ (slice (P^n) m).natDegree) :
    (slice R (m-1)).natDegree + k ≤ (A*slice (P^n) m).natDegree := by
  have hl := (Nat.le_mul_of_pos_left m hk).trans hd
  have ht' := h.estimate_ratio hpow hnp hp hm hb (by decide) (j := (slice (P^n) m).natDegree) (by ring)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (along_degree le_rfl b) (i := (slice R (m-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity)
    (by simp; rw [add_mul,one_mul,mul_comm (b:ℤ)]; omega)
  norm_num at ht'
  rw [natDegree_mul ha ht]
  by_contra! hn
  have hv : ((slice (P^n) m).natDegree:ℤ)+A.natDegree-(slice R (m-1)).natDegree < k := by omega
  have h₁ := mul_lt_mul_of_pos_right hv (Int.natCast_pos.mpr hm)
  have h₂ : (k:ℤ)*m ≤ (slice (P^n) m).natDegree := by exact_mod_cast hd
  have : (0:ℤ) < 0 := by linear_combination ht' + h₁ + h₂
  omega

theorem Fraction.finite_ratio (h : Fraction (P^n) (Q^p) m A R) (hpow : 0 < p) (hnp : 0 < n)
    (hp : Bound (axis 1) (P^n) m) (hj : Keller P Q)
    (ha : slice (P^n) m ≠ 0) (hr : slice R (m-1) ≠ 0) (hz : (slice (P^n) m).rootMultiplicity z < m) :
    A.rootMultiplicity z+(slice (P^n) m).rootMultiplicity z ≤ (slice R (m-1)).rootMultiplicity z := by
  let l := (slice (P^n) m).rootMultiplicity z
  have h' := h.translate z
  rw [map_pow,map_pow] at h'
  have hJ := jac_source ((translateX_keller z).comp hj)
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hm : (l:ℤ) < m := by unfold l; omega
  have hle : (m:ℤ) ≤ m*m := by
    exact le_mul_of_one_le_right (by omega) (by omega)
  have hp' := hp.translateX_y z
  have hw' := hp.finite hz
  have h₀ := coeff _ _ ha
  rw [map_pow] at hp' hw' h₀
  have ht := h'.estimate_ratio hpow hnp hp' (by omega) hw' (by decide)
    (j := l) (by dsimp only [l]; ring) h₀ (along_finite A z m) (coeff _ _ hr)
    hJ (by decide) (by simp; omega) (by norm_num; rw [sub_mul,one_mul]; omega)
  by_contra! hn
  have hh : ((slice R (m-1)).rootMultiplicity z:ℤ) ≤ A.rootMultiplicity z + (l:ℤ) - 1 := by
    unfold l; omega
  norm_num at ht
  unfold l at *
  have hbad : (0:ℤ) < 0 := by linear_combination ht + mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg m) + hm
  exact lt_irrefl _ hbad

end J2.Residue
