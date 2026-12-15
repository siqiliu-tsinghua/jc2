module

public import J2.MomentOrder.Order
public import J2.RationalMoment.Lower
public import J2.Residue.LinearWeight
public import J2.Residue.WeightedDirection

/-! # Transport of vanishing rational moments to finite jets -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B R S : Plane K} {A : K[X]}
    {m d p i j N E F : ℕ} {a b r s : ℤ}

/-- Change coordinates while keeping the prescribed offsets of both
polynomials. The auxiliary clearing polynomial may take a larger offset. -/
theorem change_zero (h : NullResidue P Q m) (hm : 0 < m) (ha₀ : a ≠ 0)
    (hp : Bound (dir a b) P r) (hq : Bound (dir a b) Q s) :
    NullResidue (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q) m := by
  obtain ⟨A,R,ha,hg,hr⟩ := h
  obtain ⟨L,hl⟩ := hg.data
  obtain ⟨v,hv⟩ := bound_exists L (dir a b)
  obtain ⟨w,hw⟩ := bound_exists (along A) (dir a b)
  let u := max w (v+r-s)
  have hA := hw.mono (le_max_left w (v+r-s))
  have hL : Bound (dir a b) L (u+s-r) := hv.mono (by unfold u; omega)
  obtain ⟨U,hU⟩ := (reindex_y (w := dir a b) u (along_bound A)).of_along
  refine ⟨U,reindex (dir a b) (u+s) 1 R,?_,⟨reindex_y (u+s) hg.low,reindex (dir a b) (u+s-r) 1 L,?_⟩,?_⟩
  · intro he
    have ht := hA (idx A.natDegree 0) (MvPolynomial.mem_support_iff.mpr (by
      change entry (along A) A.natDegree 0 ≠ 0
      rw [← slice_coeff,slice_along,ite_eq_left rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr ha))
    rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul,add_zero] at ht
    have hv := hA.dir_entry (u := (u-A.natDegree*a).toNat) (i := A.natDegree) (j := 0)
      ha₀ (by simp; omega)
    rw [hU,← slice_coeff,← slice_coeff,slice_along,slice_along,ite_eq_left rfl,
      ite_eq_left rfl,he,coeff_zero,coeff_natDegree] at hv
    exact leadingCoeff_ne_zero.mpr ha hv.symm
  · rw [← hU,← hA.reindex_mul hq,hl,map_add,← hp.reindex_mul hL,show r+(u+s-r) = u+s by ring]
  have hh : Bound (axis 1) R (↑(m-1:ℕ)) := hg.low.mono (by omega)
  exact (reindex_y _ (hh.drop_slice hr)).slice_zero (by omega)

theorem lower (h : Below P Q m d) (hm : 0 < m) (ha₀ : a ≠ 0)
    (hp : Bound (dir a b) P r) (hq : Bound (dir a b) Q s) :
    Below (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q) m d := by
  apply Below.of_monomials
  intro p hd
  have hy := (bound_y K (dir a b)).pow p
  have ht := change_zero (h.monomial hd) hm ha₀ hp (hy.mul hq)
  rwa [hy.reindex_mul hq,reindex_ypow] at ht

theorem zero_jet (h : NullResidue P Q m) (hm : 0 < m)
    (hp : Bound (axis 1) P m) (ha : (slice P m).eval 0 ≠ 0) (hN : 0 < N) :
    ∃ B S, Piece P Q B S m N ∧ border P = C ((slice P m).eval 0)*border B ∧
      ∀ i < N, entry S i (m-1) = 0 := by
  obtain ⟨A,R,hA,hR,hr⟩ := h
  have ht : Top (axis 1) P m := by
    refine top_of_mem hp (m := idx 0 m) ?_ (by rw [wt_axis,idx_right])
    apply MvPolynomial.mem_support_iff.mpr
    change entry P 0 m ≠ 0
    rw [← slice_coeff,coeff_zero_eq_eval_zero]
    exact ha
  obtain ⟨_,hq⟩ := bound_exists Q (axis 1)
  obtain ⟨n,V,hV⟩ := fraction hp hm hq
  have hz := hV.cross (a := 1) (b := 1) (D := A) (S := R) (by simpa using hR) ht
  rw [map_one,one_mul,hr,mul_zero] at hz
  have h₀ := (mul_eq_zero.mp hz).resolve_left hA
  obtain ⟨B,U,hb,hp',hu⟩ := hV.jet hp hm ha hq hN
  rw [h₀,zero_sub,dvd_neg] at hu
  have hc := coprime_linear (show ((slice P m)^n*slice P m).eval 0 ≠ 0 by
    rw [eval_mul,eval_pow]; exact mul_ne_zero (pow_ne_zero _ ha) ha)
  rw [map_zero,sub_zero] at hc
  refine ⟨B,U,hb,hp',fun i hi => ?_⟩
  rw [← slice_coeff]
  exact X_pow_dvd_iff.mp (hc.pow_left.dvd_of_dvd_mul_left hu) i hi

/-- Any piece over the whole finite column can be used to test the
lower moments. -/
theorem initial (h : Below P Q m d) (hm : 0 < m)
    (hp : Bound (axis 1) P m) (ha : (slice P m).eval 0 ≠ 0)
    (g : Piece P S B R m N) (hi : i < N) : Initial P Q B m N (i+1) d := by
  intro q hq
  obtain ⟨D,V,hv,he,ht⟩ := zero_jet (h.monomial hq) hm hp ha (by omega : 0 < N)
  have hh := g.border_of_degree (by omega) hv.monic.border_monic hv.monic.border_degree ha he
  exact ⟨V,replace_factor hv g hh.symm,fun j hj => ht j (by omega)⟩

theorem ratio_of_source {c : ℤ} (h : Source P Q E F c) : Ratio P Q E F c := by
  have ht : Order P Q E F c := by
    obtain ⟨u,hu⟩ := h
    rw [Order,hu]
    exact dvd_mul_left _ _
  simpa using (ht.power 1).as_ratio

theorem coefficient_place [CharZero K] [IsAlgClosed K]
    (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hr : entry R i (m-1) ≠ 0)
    {c : ℤ} (hj : Source P Q E F c) (hc : c*m ≤ E) :
    ∃ (z : K) (k q : ℕ), 0 < k ∧ k ≤ m ∧ (border P).rootMultiplicity z = k ∧
      q ≤ d ∧ (d+1)*k ≤ (q+1)*m ∧ ((q:ℤ)+1)*E ≤ ((E:ℤ)+i-F)*k := by
  obtain ⟨B,W,j,N,hg,hj',hi,hn⟩ := h.nonzero_piece hp hm ht hr E
  obtain ⟨z,k,l,q,D,S,hk,hkm,hz,hl,hq,he,hS,hD,hZ,hv⟩ :=
    pick hg hm (by omega) (initial hb hm hp ht hg (by omega)) hn
  refine ⟨z,k,q,hk,hkm,hz,hq,he,?_⟩
  by_contra! hh
  exact hv (centered hS hD hk ((ratio_of_source hj).centered z) (less_count hc hkm)
    (by omega) ((mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)).trans_lt hh) hZ)

theorem whole {k q : ℕ} {L G : ℤ}
    (hk : 0 < k) (he : (d+1)*k ≤ (q+1)*m) (hG : 0 ≤ G)
    (hh : ((q:ℤ)+1)*G ≤ L*k) : ((d:ℤ)+1)*G ≤ L*m := by
  have he' : ((d:ℤ)+1)*k ≤ ((q:ℤ)+1)*m := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hk)
  linear_combination mul_le_mul_of_nonneg_right he' hG +
    mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg m)

theorem coefficient [CharZero K] [IsAlgClosed K]
    (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hr : entry R i (m-1) ≠ 0)
    {c : ℤ} (hj : Source P Q E F c) (hc : c*m ≤ E) :
    ((d:ℤ)+1)*E ≤ ((E:ℤ)+i-F)*m := by
  obtain ⟨_,_,_,hk,_,_,_,he,hh⟩ := coefficient_place h hb hp hm ht hr hj hc
  exact whole hk he (Int.natCast_nonneg _) hh

end J2.MomentOrder
