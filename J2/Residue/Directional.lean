module

public import J2.Residue.Division

/-!
# Transporting a residue bound in an arbitrary direction

A common large offset for Q, the quotient and the remainder suffices.
It cancels out of the estimate, so no degree bound on a pseudo-quotient
and no choice of a minimal denominator is required.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q R : Plane K} {m i j u E F : ℕ} {a b d r s c : ℤ}
  {A : Polynomial K}

theorem Bound.dir_entry (h : Bound (dir a b) P r) (ha : a ≠ 0)
    (he : (i:ℤ)*a+u+j*b = r) :
    entry (reindex (dir a b) r 1 P) u j = entry P i j := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hh := h l hl
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have ht : idx (r-((l 0:ℤ)*a+l 1*b)).toNat (l 1) = idx u j ↔ l = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      have he' : (l 0:ℤ) = i := mul_right_cancel₀ ha (by omega)
      exact exp_ext (by rw [idx_left]; omega) (by simp)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [ht]

theorem Bound.dir_top (h : Bound (dir a b) P r) (ha : a ≠ 0)
    (he : (i:ℤ)*a+m*b = r) (hn : (slice P m).coeff i ≠ 0) :
    (slice (reindex (dir a b) r 1 P) m).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,slice_coeff,h.dir_entry (i := i) ha (by simpa using he),
    ← slice_coeff]
  exact hn

theorem bound_exists (P : Plane K) (w : Weight) : ∃ a, Bound w P a := by
  by_cases hn : P = 0
  · exact ⟨0,hn ▸ bound_zero _ _⟩
  obtain ⟨a,h⟩ := top_exists w hn
  exact ⟨a,h.bound⟩

theorem Bound.of_along (h : Bound (axis 1) P 0) : ∃ A : Polynomial K, P = along A := by
  refine ⟨slice P 0,slice_ext fun j => ?_⟩
  rw [slice_along]
  split
  · congr 1; omega
  · exact h.slice_zero (by omega)

namespace Residue

theorem Source.dir_change (h : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hp : Bound (dir a b) P r) (hq : Bound (dir a b) Q s)
    (he : 0 ≤ r-a*E) (hf : 0 ≤ s-a*F) :
    Source (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q)
      (r-a*E).toNat (s-a*F).toNat (b-a*c) := by
  obtain ⟨J,hJ⟩ := h
  have hw : dir a b = inward (-b) (-a) := by simp [inward]
  rw [hw] at hp hq
  have ht := inward_source hp hq hJ
  rw [← hw,Int.toNat_of_nonneg (sub_nonneg.mpr hc),show -a*E+r = r-a*E by ring,
    show -a*F+s = s-a*F by ring,
    show r+s+ -b+ -a*((E:ℤ)+F-c) = r-a*E+(s-a*F)-(b-a*c) by ring] at ht
  refine ⟨((-a : ℤ) : K)*J,?_⟩
  rw [Int.toNat_of_nonneg he,Int.toNat_of_nonneg hf]
  exact ht

theorem Fraction.dir_change (h : Fraction P Q m A R) (ha : Bound (dir a b) (along A) d)
    (hp : Bound (dir a b) P r) (F : ℕ) :
    ∃ s : ℤ, ∃ U : Polynomial K, a*F ≤ s ∧ Bound (dir a b) Q s ∧
      Bound (dir a b) R (d+s) ∧
      Fraction (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q) m U
        (reindex (dir a b) (d+s) 1 R) := by
  obtain ⟨L,hl⟩ := h.data
  obtain ⟨u,hu⟩ := bound_exists Q (dir a b)
  obtain ⟨v,hv⟩ := bound_exists L (dir a b)
  obtain ⟨t,ht⟩ := bound_exists R (dir a b)
  let s := max (max (a*F) u) (max (v+r-d) (t-d))
  have hq : Bound (dir a b) Q s := hu.mono (by unfold s; omega)
  have hL : Bound (dir a b) L (d+s-r) := hv.mono (by unfold s; omega)
  obtain ⟨U,hU⟩ := (reindex_y (w := dir a b) d (along_bound A)).of_along
  refine ⟨s,U,by unfold s; omega,hq,ht.mono (by unfold s; omega),reindex_y _ h.low,
    reindex (dir a b) (d+s-r) 1 L,?_⟩
  rw [← hU,← ha.reindex_mul hq,hl,map_add,← hp.reindex_mul hL,show r+(d+s-r) = d+s by ring]

theorem Fraction.pole [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hr : entry R i (m-1) ≠ 0)
    (hj : Source P Q E F c) (hc : c*m ≤ E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (border P).rootMultiplicity z = k ∧
      (E:ℤ) ≤ ((E:ℤ)+i-F)*k := by
  let N := i+2*E+1
  obtain ⟨d,hd⟩ := bound_exists Q (axis 1)
  obtain ⟨B,W,hw,_,he⟩ := h.jet (N := N) hp hm ht hd (by unfold N; omega)
  have hx : ∃ j ≤ i, entry W j (m-1) ≠ 0 := by
    by_contra! hn
    have hv : Polynomial.X^(i+1) ∣ slice W (m-1) :=
      Polynomial.X_pow_dvd_iff.mpr fun j h' => by rw [slice_coeff,hn _ (by omega)]
    have hu := (pow_dvd_pow Polynomial.X (by unfold N; omega : i+1 ≤ N)).trans he
    have hR := (dvd_sub_left (dvd_mul_of_dvd_right hv (A*slice P m))).mp hu
    rw [← slice_coeff] at hr
    exact hr (Polynomial.X_pow_dvd_iff.mp hR i (by omega))
  obtain ⟨j,hj',hn⟩ := hx
  obtain ⟨z,k,U,V,hk,hle,hz,h₁,h₂,h₃⟩ := hw.pole hm (by unfold N; omega : j < N) hn
  have hi : j+2*E < N := by unfold N; omega
  exact ⟨z,k,hk,hle,hz,(h₁.weight hk h₂ hi h₃ (hj.centered z) (less_count hc hle)).trans
    (mul_le_mul_of_nonneg_right (by omega) (by omega))⟩

theorem Fraction.direction [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir a b) r P).rootMultiplicity z = k ∧
      r-a*E ≤ (r-a*E+d+a*F-i*a-((m:ℤ)-1)*b)*k := by
  obtain ⟨s,U,hF,hq,hR,h'⟩ := h.dir_change hA hw F
  have h₁ := hj.dir_change hc hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+s-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+s-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨z,k,hk,hm',hz,ht⟩ := h'.pole (reindex_y _ hp) hm h₂ (h₃.symm ▸ hr) h₁ (by omega)
  rw [hw.border_reindex] at hz
  rw [Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF),hu,
    Nat.cast_sub hm,Nat.cast_one] at ht
  refine ⟨z,k,hk,hm',hz,?_⟩
  convert ht using 2
  ring

theorem Fraction.estimate [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    r-a*E ≤ (r-a*E+d+a*F-i*a-((m:ℤ)-1)*b)*m := by
  obtain ⟨_,_,hk,hle,_,hZ⟩ := h.direction hp hm hw ha he hn hA hr hj hc hE hg
  exact hZ.trans (mul_le_mul_of_nonneg_left (by omega)
    (nonneg_of_mul_nonneg_left (hE.trans hZ) (by omega)))

end Residue
end J2
