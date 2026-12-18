module

public import J2.Mother26.Angle.Obstruction

/-! # A three by three Hankel determinant of the angular coefficients -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial
open scoped Classical

open Mother26.Angle

def det {R : Type*} [Add R] [Sub R] [Mul R] (a b c d e : R) :=
  a*(c*e-d*d)-b*(b*e-c*d)+c*(b*d-c*c)

theorem map_det {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S] {p : R → S → Prop} (h : Compatible p)
    {a b c d e : R} {A B C D E : S} (ha : p a A) (hb : p b B) (hc : p c C)
    (hd : p d D) (he : p e E) : p (det a b c d e) (det A B C D E) :=
  h.add (h.sub (h.mul ha (h.sub (h.mul hc he) (h.mul hd hd)))
    (h.mul hb (h.sub (h.mul hb he) (h.mul hc hd))))
    (h.mul hc (h.sub (h.mul hb hd) (h.mul hc hc)))

variable {K : Type*} [Field K]

theorem det_scale (u a b c d e : K) :
    det (u^7*a) (u^8*b) (u^9*c) (u^10*d) (u^11*e) = u^27*det a b c d e := by
  unfold det
  ring

theorem det_zero [CharZero K] {a b c d e γ η : K}
    (ha : 16*c+4*γ*b+η*a = 0) (hb : 16*d+4*γ*c+η*b = 0)
    (hc : 16*e+4*γ*d+η*c = 0) : det a b c d e = 0 := by
  unfold det
  linear_combination (b*d-c*c)*ha/16 - (a*d-c*b)*hb/16 + (a*c-b*b)*hc/16

end J2.Wide378.Thirty
