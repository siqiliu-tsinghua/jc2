module

public import J2.Residue.Single
public import J2.Residue.AtFace
public import J2.Residue.Ramify

/-! # Comparing the first residue on a crossing with a single horizontal pole -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H T : Plane K} {z : K} {g r s M B u v D c k A N i e w : ℕ}

/-- At a unique heavy centre, the first nonzero coefficient of a crossing
bounds the decay of the horizontal residue at infinity. -/
theorem Branch.single_face (h : Branch P Q H z g r s M B u v D c k)
    (hh : Horizontal P Q T r s A B)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hb : 0 < r*B) (hi : i < N) (he : s*D+u = r*D+e) (hw : 0 < w)
    (ha : w*B ≤ A) (ht : e < v*w+i)
    (hp : ∀ {U V L W : Plane K} {J : K},
      Poles.Face r s D c B U V (GD.unitLeading (col H)) J →
      Piece U V L W (r*B) N → border L = border U →
      (∀ j < i, entry W j (r*B-1) = 0) ∧ entry W i (r*B-1) ≠ 0) : False := by
  have hP := h.minimal.horizontal hh.left
  have hQ := h.minimal.horizontal_right hh.right
  obtain ⟨n,R,hr⟩ := fraction hP.bound hb hQ.bound
  have hn := pow_ne_zero n hh.top_orders.1
  obtain ⟨U,V,L,W,J,hf,hw',hl,hx⟩ := h.face_piece hP hb he (Nat.zero_le i |>.trans_lt hi) hr
  obtain ⟨hz,ho⟩ := hp hf hw' hl
  have hd : X^i ∣ slice W (r*B-1) := X_pow_dvd_iff.mpr fun j hj => by
    rw [slice_coeff]; exact hz j hj
  obtain ⟨hne,hk⟩ := hx.ramified_order h.edge.pos
    (mul_ne_zero hn hh.top_orders.1) hi hd (by rw [slice_coeff]; exact ho)
  have hl := hh.single_pole hs hr hn hne (k := w-1) (by
    by_contra! hh
    have hm := Nat.mul_le_mul_left v (show
        (slice R (r*B-1)).rootMultiplicity 0+w ≤
        ((slice P (r*B))^n*slice P (r*B)).rootMultiplicity 0 by omega)
    rw [mul_add] at hm
    omega)
  have hu := hh.infinity hr hn hne hw ha
  omega

end J2
