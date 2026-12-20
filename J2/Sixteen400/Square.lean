module

public import J2.Sixteen400.Residue
public import J2.FiveMixed.Balance

/-! # The signed amplitudes on the fivefold cover -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable [CharZero K]

theorem Correction.values (h : Correction P Q f W p J) (hz : f.eval z = 0) (hj : J ≠ 0) :
    20*(derivative f).eval z*(p.eval z)^2 = 3*J ∧
      6*(derivative f).eval z*(derivative p).eval z +
        5*(derivative (derivative f)).eval z*p.eval z = 0 := by
  obtain ⟨R,hr⟩ := h.square
  have h₁ := congrArg (eval z) hr
  have h₂ := congrArg (eval z) (congrArg (derivative (R := K)) hr)
  have h₃ := congrArg (eval z) h.source
  have h₄ := congrArg (eval z) (congrArg (derivative (R := K)) h.source)
  norm_num [derivative_mul,derivative_pow,hz] at h₁ h₂ h₃ h₄
  have he : 20*(derivative f).eval z*(p.eval z)^2 = 3*J := by
    linear_combination h₃/3+10*(derivative f).eval z*h₁
  refine ⟨he,?_⟩
  have hp : p.eval z ≠ 0 := by intro H; simp [H,hj] at he
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  linear_combination h₄/2+(5/2)*(derivative (derivative f)).eval z*h₁+
    (3/2)*(derivative f).eval z*h₂

theorem Correction.weight (h : Correction P Q f W p J) (hf : f ≠ 0) (hj : J ≠ 0)
    (hz : f.rootMultiplicity z = 1) (hp : border P = f^3)
    (hv : Value (center z P) (center z (y K*Q)) 3 N 7 v) (hn : 7 < N) :
    2160*(derivative f).eval z^7*v^2 =
      J*(6*(derivative f).eval z-11*z*(derivative (derivative f)).eval z)^2 := by
  obtain ⟨h₁,h₂⟩ := h.values (z := z) ((rootMultiplicity_pos hf).mp (by omega)) hj
  have he := h.read hf hz hp hv hn
  let t := 6*(derivative f).eval z-11*z*(derivative (derivative f)).eval z
  have ht : 18*(derivative f).eval z^3*v = t*p.eval z := by
    unfold t
    linear_combination 6*he+z*h₂
  change _ = J*t^2
  linear_combination (20/3)*(derivative f).eval z*(18*(derivative f).eval z^3*v+t*p.eval z)*ht+
    (1/3)*t^2*h₁

def slope (l : K[X]) (a : K) := a*(derivative l).eval a

def bend (l : K[X]) (a : K) := a^2*(derivative (derivative l)).eval a

open GD in
omit [CharZero K] in
theorem second_deriv (h : Orbits f l 5 1) (z : K) :
    z*(derivative (derivative f)).eval z = 30*slope l (z^5)+25*bend l (z^5) := by
  rw [h.split,pow_one]
  simp only [derivative_add,derivative_mul,derivative_expand,derivative_X,derivative_one,
    derivative_natCast,derivative_pow,eval_add,eval_mul,eval_X,eval_pow,expand_eval,eval_one,
    eval_zero,eval_natCast,slope,bend]
  norm_num
  ring

end J2.Sixteen400
