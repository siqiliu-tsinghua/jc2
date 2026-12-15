module

public import J2.Cover.Full
public import J2.Residue.Side

/-! # Residue expansion with all the roots of the actual crossing -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K]
  {P Q H R : Plane K} {z : K} {r s g M B u v D c k e N : ℕ} {A : Polynomial K}

/-- The finite piece on an unshifted crossing retains its actual normalized
border. In particular one can read the orders of all its other roots. -/
theorem Branch.face_piece_character (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : s*D+u = r*D+e)
    (hN : 0 < N) (hr : Fraction P Q (r*B) A R) :
    ∃ (U V T W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Cover.Character u v (r*D) U ∧ Cover.Character u v (s*D) V ∧
      Piece U V T W (r*B) N ∧ border T = border U ∧
      Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  have ht : (slice (C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P) (r*B)).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^r).natDegree = r*B by
      rw [Polynomial.natDegree_pow,hf.degree]),Polynomial.coeff_natDegree,
        (hf.monic.pow r).leadingCoeff]
  obtain ⟨T,W,hw,hT,hx⟩ := hr.cover hp hm h.edge.pos h.leading_left.bound
    h.leading_right.bound ha hb he hN (ht.trans_ne one_ne_zero)
  rw [ht,map_one,one_mul] at hT
  exact ⟨_,_,T,W,J,hf,Cover.from_mixed h.edge.pos h.leading_left.bound a,
    Cover.from_mixed h.edge.pos h.leading_right.bound b,hw,hT.symm,hx⟩

/-- The finite piece on an unshifted crossing retains its actual normalized
border. In particular one can read the orders of all its other roots. -/
theorem Branch.face_piece (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : s*D+u = r*D+e)
    (hN : 0 < N) (hr : Fraction P Q (r*B) A R) :
    ∃ (U V T W : Plane K) (J : K),
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Piece U V T W (r*B) N ∧ border T = border U ∧
      Expansion (Polynomial.expand K v (slice R (r*B-1)))
        (Polynomial.expand K v (A*slice P (r*B))) (slice W (r*B-1)) e N := by
  obtain ⟨U,V,T,W,J,hf,_,_,hw,hT,hx⟩ := h.face_piece_character hp hm he hN hr
  exact ⟨U,V,T,W,J,hf,hw,hT,hx⟩

end J2
