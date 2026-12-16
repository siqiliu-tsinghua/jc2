module

public import J2.Poles.SideFace

/-! # Full degree bounds on an intermediate positive side -/

@[expose] public section
noncomputable section
namespace J2.PositiveSide
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K}
    {r s g M B m n u v l D c γ : ℕ}

theorem full (h : PositiveSide P Q H r s g M B m n u v l D c)
    (hγ : γ = u+v) (he : D+v*g = B*γ) (hb : 0 < B) :
    ∃ U V R : Plane K, ∃ J : K, Poles.Data r s D c B γ U V R (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,_,_,hf⟩ := h.coordinates
  have hU := (Cover.level hγ he h.degrees.left h.first.bound).C_mul a
  have hV := (Cover.level hγ he h.degrees.right h.second.bound).C_mul b
  have hγ' : 0 < γ := by have := h.vp'; omega
  have hw : MonicY (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*B) := by
    refine ⟨hU.axis_of_level (by simpa using hγ'),?_⟩
    have hd : (GD.unitLeading (col H)^r).natDegree = r*B := by
      rw [Polynomial.natDegree_pow,hf.degree]
    change Bound (dir 1 γ) _ ((↑(r*B:ℕ))*(γ:ℤ)) at hU
    rw [hU.slice_corner,hf.first,← hd,Polynomial.coeff_natDegree,(hf.monic.pow r).leadingCoeff,map_one]
  obtain ⟨R,hr⟩ := table hw (Nat.mul_pos h.degrees.left_pos hb) hγ' hU hV
  exact ⟨_,_,R,J,hf.withTable hr⟩

end J2.PositiveSide
