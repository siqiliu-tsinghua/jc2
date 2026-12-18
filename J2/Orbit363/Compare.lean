module

public import J2.Orbit363.Parameters
public import J2.Orbit363.Paired

/-! # Comparing the large and small residues in homogeneous coordinates -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {f A B T R S : K[X]} {z t u a b y J ν Λ μ w : K}
open GD


private theorem compare_ratio {x y a b : K} (h : Ratio x y) (hy : y ≠ 0)
    (he : x*b = y*a) : Ratio a b := by
  rcases h with hl|hl
  · left
    apply mul_left_cancel₀ hy
    linear_combination b*hl-15*he
  right
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  linear_combination b^2*hl-(468*(x*b+y*a)+30*y*b)*he

variable [CharZero K]

private theorem compare_cross (hz : z ≠ 0)
    (hv : 16*z^8*ν+t^2*(t^4-z^4)^2*w = 0)
    (hw : 3*w^3*(small z t u)^2 = -J) :
    ν^3*(large z t u)^2*(3*(t^4)^2*(t^4-u)^2) = J*((z^4)^2*(z^4-u)^2) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (show 16*z^8 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))
  rw [← mul_assoc,← mul_assoc ((16*z^8)^3) (ν^3),← mul_pow,eq_neg_of_add_eq_zero_left hv,
    neg_eq_iff_eq_neg.mp hw.symm]
  unfold large small
  rw [← neg_sub (t^4) (z^4)]
  generalize t^4-z^4 = a, t^4-u = b, z^4-u = c
  ring

namespace Mixed
variable (e : Mixed f A z t u)
include e

theorem incompatible [IsAlgClosed K] {Z Y : K[X]} {θ : K}
    (h : Clock 7 11 f S 1) (p : Polar Z Y θ J Λ)
    (h₂ : Residue.Amplitude Z ((X+C θ)^2*Y) ν)
    (hΛ : Λ = large z t u) (hμ : μ = small z t u)
    (hv : 16*z^8*ν+t^2*(t^4-z^4)^2*w = 0) (hw : 3*w^3*μ^2 = -J) : False := by
  subst Λ μ
  have hn : ν ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at hv
    have hz := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (pow_ne_zero _ e.tn)
      (pow_ne_zero _ (sub_ne_zero.mpr e.tx)))
    rw [hz,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul] at hw
    exact neg_ne_zero.mpr p.nonzero hw.symm
  exact (e.position h).exclude (pow_ne_zero _ e.nz)
    (compare_ratio (p.law h₂ hn) p.nonzero (compare_cross e.nz hv hw))

end Mixed

end J2.Orbit363
