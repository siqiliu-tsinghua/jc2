module

public import J2.CommonRow.Index
public import J2.Poles.SideFace
public import J2.Path.SideSeries

/-! # Comparing two mixed faces on a common ramified cover -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
    {u v w d E F m g r s A b M B l D c k γ : ℕ}

/-- Consecutive mixed faces with covering orders b and v*b. -/
theorem Bound.cover_gap (a : K) (hu : Bound (mixed u b) P E)
    (hw : Bound (mixed w (v*b)) P F) (he : v*E = F+d*m) (hg : v*u = w+d) :
    let U := C a*reindex (mixed u b) E 1 P
    Bound (inward d v) U (-((d:ℤ)*m)) ∧
    reindex (inward d v) (-((d:ℤ)*m)) 1 U = C a*reindex (mixed w (v*b)) F 1 P := by
  have hi (j : Exponent) (hj : j ∈ P.support) :
      -((d:ℤ)*m)-wt (inward d v) (idx (E-wt (mixed u b) j).toNat (j 1)) =
        F-wt (mixed w (v*b)) j := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hu j hj)),
      wt_mixed,wt_mixed]
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) he
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) hg
    push_cast at h₁ h₂
    linear_combination h₁ - (j 1:ℤ)*h₂
  constructor
  · apply Bound.C_mul
    intro x hx
    obtain ⟨j,hj,rfl⟩ := reindex_hit hx
    apply sub_nonneg.mp
    rw [hi j hj]
    exact sub_nonneg.mpr (hw j hj)
  rw [reindex_C_mul]
  congr 1
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,hi j hj]

theorem PositiveSide.full_coordinates [CharZero K]
    (h : PositiveSide P Q H r s g A b M B u v l D c)
    (hγ : γ = u+v) (he : D+v*g = b*γ) (hb : 0 < b) :
    ∃ (α β : K) (R : Plane K) (J : K), α ≠ 0 ∧ β ≠ 0 ∧
      Poles.Data r s D c b γ (C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
        (C β*reindex (mixed u v) (↑(s*D:ℕ)) 1 Q) R (GD.unitLeading (col H)) J := by
  obtain ⟨α,β,J,ha,hb',hf⟩ := h.coordinates
  have hp : Bound (mixed u v) P (↑(r*D:ℕ)) := h.first.bound
  have hq : Bound (mixed u v) Q (↑(s*D:ℕ)) := h.second.bound
  have hU := (Cover.level hγ he h.degrees.left hp).C_mul α
  have hV := (Cover.level hγ he h.degrees.right hq).C_mul β
  have hg : 0 < γ := by have := h.up'; omega
  have hw : MonicY (C α*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*b) := by
    refine ⟨hU.axis_of_level (by simpa using hg),?_⟩
    have hd : (GD.unitLeading (col H)^r).natDegree = r*b := by
      rw [Polynomial.natDegree_pow,hf.degree]
    change Bound (dir 1 γ) _ ((↑(r*b:ℕ))*(γ:ℤ)) at hU
    rw [hU.slice_corner,hf.first,← hd,Polynomial.coeff_natDegree,(hf.monic.pow r).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (Nat.mul_pos h.degrees.left_pos hb) hg hU hV
  exact ⟨_,_,_,_,ha,hb',hf.withTable hr⟩

/-- The two constant factors in the value chart can be dropped when
descending a common index, which only records orders of coefficients. -/
theorem Poles.Face.raw_column {a t J : K} {f : Polynomial K}
    (h : Poles.Face r s D c B (C a*P) (C t*Q) f J)
    (ha : a ≠ 0) (ht : t ≠ 0) (hc : 0 < c)
    (hz : 0 < f.rootMultiplicity z) (hl : f.rootMultiplicity z < B) :
    CommonRow.Column r s D ((r+s)*D-c) P Q f := by
  refine ⟨Nat.zero_lt_of_lt h.left,h.dp,Nat.sub_lt (hc.trans_le h.bound) hc,h.monic.ne_zero,
    ⟨z,hz,by rwa [h.degree]⟩,⟨a⁻¹,inv_ne_zero ha,?_⟩,⟨t⁻¹,inv_ne_zero ht,?_⟩,
    J/(a*t),div_ne_zero h.jn (mul_ne_zero ha ht),?_⟩
  · rw [← h.first,map_mul,border_C,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  · rw [← h.second,map_mul,border_C,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  have he := h.equation
  rw [localJac_scale] at he
  apply mul_left_cancel₀ (show C (a*t) ≠ 0 from C_ne_zero.mpr (mul_ne_zero ha ht))
  rw [he,← mul_assoc,← map_mul,mul_div_cancel₀ _ (mul_ne_zero ha ht)]

end J2
