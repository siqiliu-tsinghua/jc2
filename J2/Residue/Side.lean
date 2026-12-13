module

public import J2.Residue.Ramify

/-! # A ramified side above a crossing of integral slope -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R U V : Plane K} {u v d E F m i N e : ℕ}
    {a b : K} {A : Polynomial K}

theorem Residue.ramify_monomial (v : ℕ) (j : Exponent) (c : K) :
    ramify v (monomial j c) = monomial (idx (v*j 0) (j 1)) c := by
  rw [monomial_pair,monomial_pair,map_mul,map_mul,map_pow,map_pow,ramify_x,ramify_y,
    ramify_C,idx_left,idx_right,pow_mul]

theorem Bound.ramified_gap {w : ℕ} (hu : Bound (mixed u v) P E)
    (hw : Bound (mixed w 1) P F) (he : E = v*F+d*m) (hg : u = v*w+d) :
    Bound (inward d 1) (reindex (mixed u v) E 1 P) (-((d:ℤ)*m)) ∧
    reindex (inward d 1) (-((d:ℤ)*m)) 1 (reindex (mixed u v) E 1 P) =
      ramify v (reindex (mixed w 1) F 1 P) := by
  have hi (j : Exponent) (hj : j ∈ P.support) :
      -((d:ℤ)*m)-wt (inward d 1) (idx (E-wt (mixed u v) j).toNat (j 1)) =
        v*(F-wt (mixed w 1) j) := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu j hj)),
      wt_mixed,wt_mixed,he,hg]
    push_cast
    ring
  constructor
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := reindex_hit hl
    apply sub_nonneg.mp
    rw [hi j hj]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hw j hj))
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hi j hj,
    ramify_monomial,idx_left,idx_right,Int.toNat_mul (by positivity) (sub_nonneg.mpr (hw j hj)),
    Int.toNat_natCast]

theorem Bound.undo_cover (h : Bound (mixed u v) P E) :
    scaleY (Polynomial.X^u) (reindex (mixed u v) E 1 P) = x K^E*ramify v P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have he := h _ hl
  rw [reindex_term,scaleY,map_mul,map_mul,map_pow,map_pow,map_pow,subst_C,subst_x,subst_y,
    along_X,mul_pow,← pow_mul,← mul_assoc (x K^_),← pow_add,ramify_monomial,monomial_pair,
    idx_left,idx_right]
  rw [wt_mixed] at he ⊢
  have ht : ((E:ℤ)-(u*l 1-(v:ℤ)*l 0)).toNat+u*l 1 = E+v*l 0 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (by omega),Nat.cast_add,Nat.cast_mul]
    omega
  rw [ht,pow_add]
  ring

theorem Bound.cover_lift (h : Bound (mixed u v) P E) (a : K) :
    scaleY (Polynomial.X^u) (J2.subst (x K) (moveY (Polynomial.C 0))
      (C a*reindex (mixed u v) E 1 P)) = x K^E*(C a*ramify v P) := by
  simp only [moveY,map_zero,sub_zero,subst_id,map_mul,h.undo_cover]
  rw [show scaleY (Polynomial.X^u) (C a) = C a from subst_C _ _ _]
  ring

theorem Residue.Fraction.cover (h : Fraction P Q m A R) (hp : Top (axis 1) P m)
    (hm : 0 < m) (hv : 0 < v) (h₁ : Bound (mixed u v) P E) (h₂ : Bound (mixed u v) Q F)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : F+u = E+e) (hN : 0 < N)
    (ht : (slice (C a*reindex (mixed u v) E 1 P) m).eval 0 = 1) :
    ∃ B W, Piece (C a*reindex (mixed u v) E 1 P) (C b*reindex (mixed u v) F 1 Q)
        B W m N ∧ border B = border (C a*reindex (mixed u v) E 1 P) ∧
      Expansion (Polynomial.expand K v (slice R (m-1))) (Polynomial.expand K v (A*slice P m))
        (slice W (m-1)) e N := by
  have hw := (h.ramified v).column (ramify_top hp hv) hm ((reindex_y _ hp.bound).C_mul _)
    (h₁.cover_lift a) (h₂.cover_lift b) ha hb he ht hN
  rwa [slice_ramify,slice_ramify,← map_mul] at hw

end J2
