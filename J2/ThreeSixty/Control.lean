module

public import J2.RatioMoment.Heavy
public import J2.Path.Covered

/-! # Horizontal estimates retaining the characters of a cyclic cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {r s A B M u v D c k e : ℕ}

theorem controlled (g : Branch P Q H z (A+B) r s M B u v D c k)
    (t : Centered P Q r s A B M) (ha : B ≤ A) (hm : A ≤ M+B)
    (hb : D+v*M = u*B) (he : s*D+u = r*D+e) :
    ∃ U V J, Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Cover.Character u v (r*D) U ∧ Cover.Character u v (s*D) V ∧
      RatioMoment.Control U V (r*B) (r*D) (s*D) := by
  obtain ⟨T,h⟩ := t.toNormal.horizontal_data
  obtain ⟨U,V,J,w,hp,hq,sr⟩ := PairColumns.series_character g (h.minimal.horizontal h.left)
    (Nat.mul_pos h.data.left_pos h.pos) he
  refine ⟨U,V,J,w,hp,by simpa using hq 0,?_⟩
  simpa only [one_mul,pow_one] using RatioMoment.control h ha (h.only_center t hm)
    (h.order_zero t) (by decide : 0 < 1) (by decide : 0 < 1) g.edge.pos
    (U := U) (V := V) (e := e) (L := s*D) (by simp only [pow_one,one_mul]; exact @sr) hb (by simpa)
    (by simpa [w.first] using w.monic.pow r) (by simp [w.first,natDegree_pow,w.degree])

end J2.ThreeSixty
