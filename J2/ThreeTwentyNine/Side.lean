module

public import J2.Poles.SideFace
public import J2.Residue.SingleSeries

/-! # Strict horizontal decay at an intermediate positive side -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
    {r s g M B m n u v l D c A N w e : ℕ}

/-- The horizontal pole estimate also applies at a positive intermediate
side. The two scale factors are retained for comparison with a later side. -/
theorem single_series (h : PositiveSide P Q H r s g M B m n u v l D c)
    (hh : Horizontal P Q T r s A B)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hb : 0 < r*B) (hn : 0 < N) (he : s*D+u = r*D+e)
    (hw : 0 < w) (ht : w*B ≤ A ∨ (w-1)*B < A ∧ 1 < w) :
    ∃ (a b J : K), a ≠ 0 ∧ b ≠ 0 ∧ Poles.Face r s D c B
      (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
      (C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (GD.unitLeading (col H)) J ∧
      ∀ i < N, e < v*w+i → AtIndex
        (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
        (C b*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) (r*B) N i 0 := by
  obtain ⟨a,b,J,ha,hb',hf⟩ := h.coordinates
  have hP := hh.minimal.horizontal hh.left
  have hQ := hh.minimal.horizontal_right hh.right
  obtain ⟨p,R,hr⟩ := fraction hP.bound hb hQ.bound
  have hm := pow_ne_zero p hh.top_orders.1
  have ht' : (slice (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*B)).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^r).natDegree = r*B by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,
        (hf.monic.pow r).leadingCoeff]
  obtain ⟨L,W,hW,_,hx⟩ := hr.cover hP hb h.vp' h.first.bound h.second.bound ha hb' he hn
    (ht'.trans_ne one_ne_zero)
  obtain ⟨k,hk⟩ := only_denominator hh hs hr hm
  refine ⟨a,b,J,ha,hb',hf,?_⟩
  intro i hi hi'
  refine ⟨_,_,hW,?_⟩
  rw [← slice_coeff]
  apply hx.vanish (mul_ne_zero hm hh.top_orders.1) hk h.vp' hi _ hi'
  intro hne
  rcases ht with ht|⟨ht,h₁⟩
  · exact hh.infinity hr hm hne hw ht
  have := hh.ceiling hr hm hne (by omega : 0 < w-1) ht
  omega

end J2.PositiveSide
