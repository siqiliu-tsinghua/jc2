module

public import J2.Mother26.Angle.Bezout
public import J2.Mother26.Angle.Parameter

/-! # The mother clock and the angle obstruction have no common zero -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial Data

variable {K : Type*} [Field K] [CharP K 37] {f g l s : Polynomial K} {x t : K}

theorem no_common (hx : Check.Horner.val x clock = 0) (ht : poly t modulus = 0)
    (hz : obstruction x (poly t v6) (poly t v7) (poly t v8) (poly t v9) (poly t v10) (poly t v11) = 0) :
    False := by
  obtain ⟨u,hu⟩ := Bi.read_ok x t angular
  obtain ⟨v,hv⟩ := Bi.read_ok x t mother
  obtain ⟨w,hw⟩ := Bi.read_ok x t remainder
  have h := Bi.compatible x t
  have ho := h.map (Bi.indet_ok x t) (Bi.line_ok x t v6) (Bi.line_ok x t v7)
    (Bi.line_ok x t v8) (Bi.line_ok x t v9) (Bi.line_ok x t v10) (Bi.line_ok x t v11)
  have hh := h.sub (((ho.mul hu).add ((Bi.curve_ok x t clock).mul hv)).add
    ((Bi.line_ok x t modulus).mul hw)) (h.nat 1)
  have he := Bi.Reads.zero hh bezout_ok
  simp [hx,ht,hz] at he

theorem Reduced.exclude (h : Reduced f g l s) (hx : Check.Horner.val x clock = 0)
    (hz : obstruction x (s.coeff 6) (s.coeff 7) (s.coeff 8)
      (s.coeff 9) (s.coeff 10) (s.coeff 11) = 0) : False := by
  have hi := h.image
  rw [hi.sixth,hi.seventh,hi.eighth,hi.ninth,hi.tenth,hi.eleventh,obstruction_scale] at hz
  exact no_common hx hi.root ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hi.nz))

end J2.Mother26.Angle
