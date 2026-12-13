module

public import J2.Transfer.Infinity

/-! # Returning from infinity to an integral crossing -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Light Residue

variable {K : Type*} [Field K] {P Q : Plane K} {k l E F : ℕ}
  {R S : ℤ} {p u : Polynomial K}

/-- In the total degree chart the mixed edge of slope l has positive
weight (1,l+1). Reversing it recovers the crossing chart. -/
theorem Bound.return_edge (h : Bound (dir 1 1) P E) (g : Bound (mixed l 1) P R) :
    Bound (dir 1 ↑(l+1:ℕ)) (atInfinity E P) (E+R) ∧
      reindex (dir 1 ↑(l+1:ℕ)) (E+R) 1 (atInfinity E P) = reindex (mixed l 1) R 1 P := by
  have he (m : Exponent) (hm : m ∈ P.support) :
      wt (dir 1 ↑(l+1:ℕ)) (idx (E-wt (dir 1 1) m).toNat (m 1)) = E+wt (mixed l 1) m := by
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h m hm)),
      wt_dir,wt_mixed]
    push_cast
    ring
  constructor
  · intro e h₁
    obtain ⟨m,hm,rfl⟩ := reindex_hit h₁
    rw [he m hm]
    exact add_le_add_right (g m hm) _
  rw [atInfinity,P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [reindex_monomial,reindex_monomial,reindex_monomial,he m hm,idx_right,add_sub_add_left_eq_sub]

theorem Bound.return_shift (h : Bound (dir 1 1) P E) (g : Bound (mixed l 1) P R)
    (hd : p.natDegree < l+1) (ht : Deep (l+1) E (J2.translateY p (atInfinity E P)))
    (he : reindex (axis 0) ↑(l+1:ℕ) 1 (x K^(l+1)*y K+along p) = y K+along u) :
    Bound (axis 0) (J2.translateY u (reindex (mixed l 1) R 1 P)) R := by
  obtain ⟨hb,hc⟩ := h.return_edge g
  have hr := hb.swap_fixed hd (deep_iff_dvd.mp ht) he
  rwa [hc,add_sub_cancel_left] at hr

theorem return_pair [CharZero K] (hk : Keller P Q)
    (hb : Bound (dir 1 1) P E) (hb' : Bound (dir 1 1) Q F)
    (hp : Bound (axis 1) P k) (hs : slice P k ≠ 0) (hd : (slice P k).natDegree+k = E)
    (hm : 0 < k) (hl : 0 < l) (he : E = (l+1)*k) (hg : RegularAt (atInfinity E P) k (l+1))
    (h : Bound (mixed l 1) P R) (g : Bound (mixed l 1) Q S) :
    ∃ u : Polynomial K, u.eval 0 = 0 ∧
      Bound (axis 0) (J2.translateY u (reindex (mixed l 1) R 1 P)) R ∧
      Bound (axis 0) (J2.translateY u (reindex (mixed l 1) S 1 Q)) S := by
  obtain ⟨p,hp',h₁,h₂⟩ := common_infinity hk hb hb' hp hs hd hm (by omega) he hg
  obtain ⟨u,hu,he'⟩ := reverse_translate hp'
  exact ⟨u,hu,hb.return_shift h hp' h₁ he',hb'.return_shift g hp' h₂ he'⟩

end J2
