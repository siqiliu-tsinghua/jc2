module

public import J2.DoubleNine.Equation

/-! # Hermite interpolation at the two nonzero positions -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open Polynomial

variable {K : Type*} [Field K] {L U A : K[X]} {j u v : K}

theorem interpolate (hs : U.natDegree ≤ 3) (u v : K) :
    (u-v)^3*U.eval 0 =
      v^2*((3*u-v)*U.eval u-u*(u-v)*(derivative U).eval u) -
      u^2*((3*v-u)*U.eval v-v*(v-u)*(derivative U).eval v) := by
  rw [as_sum_range_C_mul_X_pow' U (by omega : U.natDegree < 4)]
  norm_num [Finset.sum_range_succ,derivative_mul,derivative_pow,map_ofNat]
  ring

namespace Equation
variable (h : Equation L U A j)
include h

theorem origin (hl : L = (X-C u)*(X-C v)) :
    4*(u*v)*(U.eval 0)^2 = j := by
  have he := congrArg (eval (0:K)) h.eqn
  simp [h.van,hl] at he
  linear_combination he

theorem root (hl : L = (X-C u)*(X-C v)) :
    16*u*(u-v)*(U.eval u)^2 = j := by
  have he := congrArg (eval u) h.eqn
  norm_num [hl,derivative_mul] at he
  linear_combination he

variable [CharZero K]

theorem slope (hl : L = (X-C u)*(X-C v)) :
    5*u*(u-v)*(derivative U).eval u+(13*u-5*v)*U.eval u = 0 := by
  have hn : U.eval u ≠ 0 := by
    intro hh
    apply h.nz
    rw [← h.root hl,hh]
    ring
  have he := congrArg (eval u) (congrArg derivative h.eqn)
  norm_num [hl,derivative_mul,derivative_pow,map_ofNat] at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K) ≠ 0) hn)
  linear_combination he

theorem square (hu : u ≠ 0) (hl : L = (X-C u)*(X-C v)) :
    4*(u-v)*(U.eval u)^2 = v*(U.eval 0)^2 := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K) ≠ 0) hu)
  linear_combination h.root hl - h.origin hl

theorem hermite (hl : L = (X-C u)*(X-C v)) :
    5*(u-v)^3*U.eval 0 =
      v^2*(28*u-10*v)*U.eval u-u^2*(28*v-10*u)*U.eval v := by
  have hl' : L = (X-C v)*(X-C u) := hl.trans (mul_comm _ _)
  linear_combination 5*interpolate h.small u v - v^2*h.slope hl + u^2*h.slope hl'

end Equation

end J2.DoubleNine
