module

public import J2.Seven360.Fourth.Sample

/-! # The determinant jet and the derivative of the fifth numerator -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


variable {σ τ : ℕ → K}


def determinant (N H L : K[X]) := N*L-H^2

theorem Sample.value (x : Sample M A N H L z ε J d σ) :
    (determinant N H L).eval z = (M.eval z)^2*d^12*(Clock.sample σ).D := by
  rw [determinant,eval_sub,eval_mul,eval_pow,x.fifth,x.sixth,x.seventh]
  simp only [Clock.sample]
  ring

variable [CharZero K]

theorem Sample.response (x : Sample M A N H L z ε J d σ) (h : Moves M A N H L z g u w)
    (hd : (derivative (determinant N H L)).eval z = 0) :
    d*(11*w-10*g)*(Clock.sample σ).D = u*(Clock.sample σ).F := by
  have hn := h.fifth
  have hh := h.sixth
  have hl := h.seventh
  rw [determinant,map_sub,derivative_mul,derivative_pow,eval_sub,eval_add,eval_mul,eval_mul,
    eval_mul,eval_mul] at hd
  norm_num at hd
  have h' : (11*w-10*g)*(N.eval z*L.eval z-(H.eval z)^2) =
      u*(N.eval z*H.eval z-A.eval z*L.eval z) := by
    linear_combination L.eval z*hn/2+N.eval z*hl/2-H.eval z*hh-hd
  rw [x.fifth,x.sixth,x.seventh,x.base] at h'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 x.unit) (pow_ne_zero 11 x.dn))
  simp only [Clock.sample]
  linear_combination h'

theorem Sample.slope (x : Sample M A N H L z ε J d σ) (h : Moves M A N H L z g u w)
    (hd : (derivative (determinant N H L)).eval z = 0) :
    let s := Clock.sample σ
    s.H*s.k*d^5*(derivative M).eval z = -(24*s.D+10*s.F)*g*N.eval z-
      13*s.F*(derivative N).eval z := by
  have hh := h.fifth
  have hr := x.response h hd
  rw [x.fifth,x.base] at hh
  dsimp only
  rw [x.fifth]
  let s := Clock.sample σ
  have hk : Check.value σ 257 = s.k := rfl
  rw [hk] at hh ⊢
  change s.H*s.k*d^5*_ = -(24*s.D+10*s.F)*g*(_*_*s.k)-13*s.F*_
  unfold Clock.Sample.H
  linear_combination ((22*s.D+7*s.F)*s.k*d^5)*h.mother/2+
    13*s.F*hh/2+13*M.eval z*d^4*s.k*hr

end Fourth

end J2.Seven360
