module

public import J2.Residue.Infinity
public import J2.Residue.RationalSharp

/-! # Directional estimates for the first moment of a power quotient -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R G : Plane K} {A : Polynomial K}
    {m p i j : ℕ} {a b r d t : ℤ}

theorem Fraction.dir_product_at (L₀ : ℤ) (h : Fraction P (G*Q^p) m A R)
    (ha : Bound (dir a b) (along A) d) (hp : Bound (dir a b) P r)
    (hg : Bound (dir a b) G t) (hn : 0 < p) :
    ∃ (s : ℤ) (U : Polynomial K), L₀ ≤ s ∧ Bound (dir a b) Q s ∧
      Bound (dir a b) R (d+(t+p*s)) ∧
      Fraction (reindex (dir a b) r 1 P)
        (reindex (dir a b) t 1 G*(reindex (dir a b) s 1 Q)^p) m U
        (reindex (dir a b) (d+(t+p*s)) 1 R) := by
  obtain ⟨L,hl⟩ := h.data
  obtain ⟨u,hu⟩ := bound_exists Q (dir a b)
  obtain ⟨v,hv⟩ := bound_exists L (dir a b)
  obtain ⟨w,hw⟩ := bound_exists R (dir a b)
  let s := max (max (max 0 L₀) u) (max (v+r-d-t) (w-d-t))
  have hs : 0 ≤ s := by unfold s; omega
  have hs' : s ≤ p*s := le_mul_of_one_le_left hs (by omega)
  have hq : Bound (dir a b) Q s := hu.mono (by unfold s; omega)
  have hL : Bound (dir a b) L (d+(t+p*s)-r) := hv.mono (by unfold s at *; omega)
  obtain ⟨U,hU⟩ := (reindex_y (w := dir a b) d (along_bound A)).of_along
  refine ⟨s,U,by unfold s; omega,hq,hw.mono (by unfold s at *; omega),reindex_y _ h.low,
    reindex (dir a b) (d+(t+p*s)-r) 1 L,?_⟩
  rw [← hU,← hq.reindex_pow,← hg.reindex_mul (hq.pow p),← ha.reindex_mul (hg.mul (hq.pow p)),
    hl,map_add,← hp.reindex_mul hL,show r+(d+(t+p*s)-r) = d+(t+p*s) by ring]

theorem Fraction.dir_product (h : Fraction P (G*Q^p) m A R)
    (ha : Bound (dir a b) (along A) d) (hp : Bound (dir a b) P r)
    (hg : Bound (dir a b) G t) (hn : 0 < p) :
    ∃ (s : ℤ) (U : Polynomial K), 0 ≤ s ∧ Bound (dir a b) Q s ∧
      Bound (dir a b) R (d+(t+p*s)) ∧
      Fraction (reindex (dir a b) r 1 P)
        (reindex (dir a b) t 1 G*(reindex (dir a b) s 1 Q)^p) m U
        (reindex (dir a b) (d+(t+p*s)) 1 R) := by
  exact h.dir_product_at 0 ha hp hg hn

theorem Fraction.nonzero_piece (h : Fraction P Q m A R) (hp : Bound (axis 1) P m)
    (hm : 0 < m) (ht : (slice P m).eval 0 ≠ 0) (hr : entry R i (m-1) ≠ 0)
    (E : ℕ) :
    ∃ (B W : Plane K) (j N : ℕ), Piece P Q B W m N ∧ j ≤ i ∧ j+2*E < N ∧
      entry W j (m-1) ≠ 0 := by
  let N := i+2*E+1
  obtain ⟨d,hd⟩ := bound_exists Q (axis 1)
  obtain ⟨B,W,hw,_,he⟩ := h.jet (N := N) hp hm ht hd (by unfold N; omega)
  have hx : ∃ j ≤ i, entry W j (m-1) ≠ 0 := by
    by_contra! hn
    have hv : X^(i+1) ∣ slice W (m-1) :=
      X_pow_dvd_iff.mpr fun j h' => by rw [slice_coeff,hn _ (by omega)]
    have hu := (pow_dvd_pow X (by unfold N; omega : i+1 ≤ N)).trans he
    have hR := (dvd_sub_left (dvd_mul_of_dvd_right hv (A*slice P m))).mp hu
    rw [← slice_coeff] at hr
    exact hr (X_pow_dvd_iff.mp hR i (by omega))
  obtain ⟨j,hj,hj'⟩ := hx
  exact ⟨B,W,j,N,hw,hj,by unfold N; omega,hj'⟩

theorem Fraction.weighted_direction [CharZero K] (h : Fraction P (G*Q^p) m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Keller P Q)
    (hE : 0 ≤ r) (hg : Bound (dir a b) G t) (hpow : 0 < p) :
    ∃ (V B W : Plane K) (l N F : ℕ),
      Piece (reindex (dir a b) r 1 P) (reindex (dir a b) t 1 G*V^p) B W m N ∧
      Source (reindex (dir a b) r 1 P) V r.toNat F (b+a) ∧
      l+2*r.toNat < N ∧ entry W l (m-1) ≠ 0 ∧
      r+l-↑(F*p:ℕ) ≤ r+d+t-i*a-((m:ℤ)-1)*b := by
  obtain ⟨s,U,hs,hq,hR,h'⟩ := h.dir_product hA hw hg hpow
  have hs' := (jac_source hj).dir_change (by decide) hw hq (by simpa) (by simpa)
  simp only [Nat.cast_zero,mul_zero,sub_zero,mul_neg_one,sub_neg_eq_add] at hs'
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+(t+p*s)-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+(t+p*s)-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨B,W,l,N,hw',hl,hi,hv⟩ := h'.nonzero_piece (reindex_y _ hp) hm
    (hw.dir_top ha he hn) (h₃.symm ▸ hr) r.toNat
  refine ⟨_,B,W,l,N,s.toNat,hw',hs',hi,hv,?_⟩
  rw [Nat.cast_mul,Int.toNat_of_nonneg hs]
  have ht : (l:ℤ) ≤ u := by omega
  rw [hu,Nat.cast_sub hm,Nat.cast_one] at ht
  linear_combination ht

end J2.Residue
