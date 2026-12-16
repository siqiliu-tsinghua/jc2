module

public import J2.Residue.AtFace
public import J2.Residue.PowerEquality

/-! # Reading the same face and its characters for a power of the numerator -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K]
  {P Q H R : Plane K} {z : K} {r s g M B u v D c k e N p : ℕ} {A : Polynomial K}

theorem Branch.power_piece (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : p*(s*D)+u = r*D+e)
    (hN : 0 < N) (hr : Fraction P (Q^p) (r*B) A R) :
    ∃ (U V T W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Piece U (V^p) T W (r*B) N ∧ border T = border U ∧
      Cover.Character u v (r*D) U ∧ Cover.Character u v (s*D) V ∧
      Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have ht : (slice (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*B)).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^r).natDegree = r*B by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,
        (hf.monic.pow r).leadingCoeff]
  have hq : Bound (mixed u v) (Q^p) (↑(p*(s*D):ℕ)) := by
    rw [Nat.cast_mul]
    exact h.leading_right.bound.pow p
  obtain ⟨T,W,hw,hT,hx⟩ := hr.cover hp hm h.edge.pos h.leading_left.bound
    hq ha (pow_ne_zero p hb) he hN (ht.trans_ne one_ne_zero)
  rw [Nat.cast_mul (α := ℤ) p,h.leading_right.bound.reindex_pow,map_pow,← mul_pow] at hw
  rw [ht,map_one,one_mul] at hT
  exact ⟨_,_,T,W,J,hf,hw,hT.symm,
    Cover.from_mixed h.edge.pos h.leading_left.bound a,
    Cover.from_mixed h.edge.pos h.leading_right.bound b,hx⟩

end J2
