module

public import J2.RationalMoment.Lower
public import J2.Residue.WeightedDirection
public import J2.Residue.WeightedPole

/-! # Testing rational residues in a directional chart with a local source -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R S U V G : Plane K} {A B : Polynomial K}
    {m j l E F u i N : ℕ}
    {a b c r d t : ℤ}

private theorem Fraction.reindex_test (h : Fraction P (G*Q) m A R)
    (ha : Bound (dir a b) (along A) d) (hp : Bound (dir a b) P r)
    (hg : Bound (dir a b) G t) (F : ℕ) :
    ∃ (s : ℤ) (U : Polynomial K), a*F ≤ s ∧ Bound (dir a b) Q s ∧
      Bound (dir a b) R (d+(t+s)) ∧
      Fraction (reindex (dir a b) r 1 P)
        (reindex (dir a b) t 1 G*reindex (dir a b) s 1 Q) m U
        (reindex (dir a b) (d+(t+s)) 1 R) := by
  obtain ⟨L,hl⟩ := h.data
  obtain ⟨u,hu⟩ := bound_exists Q (dir a b)
  obtain ⟨v,hv⟩ := bound_exists L (dir a b)
  obtain ⟨w,hw⟩ := bound_exists R (dir a b)
  let s := max (max (a*F) u) (max (v+r-d-t) (w-d-t))
  have hq : Bound (dir a b) Q s := hu.mono (by unfold s; omega)
  have hL : Bound (dir a b) L (d+(t+s)-r) := hv.mono (by unfold s; omega)
  obtain ⟨U,hU⟩ := (reindex_y (w := dir a b) d (along_bound A)).of_along
  refine ⟨s,U,by unfold s; omega,hq,hw.mono (by unfold s; omega),reindex_y _ h.low,
    reindex (dir a b) (d+(t+s)-r) 1 L,?_⟩
  rw [← hU,← hg.reindex_mul hq,← ha.reindex_mul (hg.mul hq),
    hl,map_add,← hp.reindex_mul hL,show r+(d+(t+s)-r) = d+(t+s) by ring]

/-- The pole retains the test polynomial. Its order can be improved by
a second zoom at any root of the directional face. -/
theorem Fraction.test_pole [CharZero K] [IsAlgClosed K] (h : Fraction P (G*Q) m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hc' : b ≤ a*c)
    (hg : Bound (dir a b) G t) :
    ∃ (z : K) (k : ℕ) (w : ℤ),
      WeightedPole (reindex (dir a b) r 1 P) (reindex (dir a b) t 1 G)
        (r-a*E).toNat w z k ∧
      w ≤ r-a*E+d+t+a*F-i*a-((m:ℤ)-1)*b := by
  obtain ⟨s,U,hF,hq,hR,h'⟩ := h.reindex_test hA hw hg F
  have h₁ := hj.dir_change hc hw hq hE (sub_nonneg.mpr hF)
  have h₂ := hw.dir_top ha he hn
  rw [slice_coeff] at hr
  have hle := hR _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_dir,idx_left,idx_right] at hle
  let u := (d+(t+s)-(i:ℤ)*a-(m-1:ℕ)*b).toNat
  have hu : (u:ℤ) = d+(t+s)-(i:ℤ)*a-(m-1:ℕ)*b := Int.toNat_of_nonneg (by omega)
  have h₃ := hR.dir_entry (i := i) (u := u) (j := m-1) ha (by omega)
  obtain ⟨B,W,l,M,hv,hl,hi,hv'⟩ := h'.nonzero_piece (reindex_y _ hp) hm
    h₂ (h₃.symm ▸ hr) (r-a*E).toNat
  obtain ⟨z,k,hz⟩ := hv.weighted_pole hm hi hv' h₁ (by omega)
  refine ⟨z,k,_,hz,?_⟩
  rw [Int.toNat_of_nonneg hE,Int.toNat_of_nonneg (sub_nonneg.mpr hF)]
  have ht : (l:ℤ) ≤ u := by omega
  rw [hu,Nat.cast_sub hm,Nat.cast_one] at ht
  linear_combination ht

end J2.Residue
