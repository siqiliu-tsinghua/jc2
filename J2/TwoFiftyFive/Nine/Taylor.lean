module

public import J2.TwoFiftyFive.Nine.Terminal
public import J2.Ninefold.Solving

/-! # The last row of the lift from the five-coefficient relation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial GD

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] {z t : A}
    {U E : Polynomial A} {i : ℕ}
open Ninefold

def direction {R : Type*} [CommRing R] (l a b c d : R) :=
  270*l-10470*a+3300*b-22100*c+5600*d

theorem derivative_identity {R : Type*} [CommRing R] (l a b c d z : R)
    (hz : z^2 = 0) :
    obstruction (10+z*l) (10+z*a) (1+z*b) (3+z*c) (z*d) =
      11*(-3000)+z*direction l a b c d := by
  unfold obstruction Moment.hankel Moment.skew minor cubic direction
  grind only

theorem derivative_dvd {R : Type*} [CommRing R] (l a b c d z : R) :
    z^2 ∣ obstruction (10+z*l) (10+z*a) (1+z*b) (3+z*c) (z*d) -
      (11*(-3000)+z*direction l a b c d) := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  let I := Ideal.span ({z^2} : Set R)
  let φ := Ideal.Quotient.mk I
  have hz : (φ z)^2 = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he := derivative_identity (φ l) (φ a) (φ b) (φ c) (φ d) (φ z) hz
  rw [map_sub,sub_eq_zero]
  simp only [obstruction,Moment.hankel,Moment.skew,minor,cubic,direction,map_add,map_mul,
    map_neg,map_sub,map_pow,map_one,map_ofNat] at he ⊢
  exact he

theorem variation_row (h : Deviation U E z t)
    (ho : obstruction (U.coeff 5) (U.coeff 6) (U.coeff 7) (U.coeff 8) (U.coeff 9) = 0) :
    extra (residue A t) (coeffs E) = 0 := by
  obtain ⟨w,hw⟩ := derivative_dvd (E.coeff 5) (E.coeff 6) (E.coeff 7) (E.coeff 8) (E.coeff 9) z
  rw [h.coeff (by decide : 5 < 22),h.coeff (by decide : 6 < 22),
    h.coeff (by decide : 7 < 22),h.coeff (by decide : 8 < 22),
    h.coeff (by decide : 9 < 22)] at ho
  norm_num [kFive] at ho
  have he : (11:A)*((-3000:ℤ):A)+z*direction (E.coeff 5) (E.coeff 6)
      (E.coeff 7) (E.coeff 8) (E.coeff 9)+z^2*w = 0 := by
    rw [Int.cast_neg,Int.cast_ofNat,← hw,ho]
    ring
  have hv := h.reduce he
  simp only [direction,map_add,map_sub,map_mul,map_ofNat,Int.cast_neg,Int.cast_ofNat] at hv
  rw [extra]
  unfold Ninefold.coeffs
  linear_combination hv

end J2.TwoFiftyFive.Nine
