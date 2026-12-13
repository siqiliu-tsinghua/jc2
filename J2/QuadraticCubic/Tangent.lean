module

public import J2.QuadraticCubic.Common

/-! # The cubic identity that forces tangency at every simple zero of b -/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic
open Polynomial

variable {K : Type*} [Field K] {A b c B e f j t : Polynomial K} {J z u : K}

def U (A b : Polynomial K) (u : K) := 4*C u*A^2-2*A*derivative b+b*derivative A

namespace Rows
variable (h : Rows A b c B e f j J)
include h

theorem cubic (hb : b ≠ 0) (he : H A b c = b*t) :
    3*B*t^3 = C J*b*(2*A*b*derivative t-6*A*derivative b*t+5*derivative A*b*t-6*t^2) := by
  let v := V A b B e f
  have hz : t*v = -C J*b^3 := by
    apply mul_left_cancel₀ hb
    rw [← mul_assoc,← he,show v = _ from rfl,h.shift_zero]
    ring
  have hz' := congrArg derivative hz
  simp only [derivative_mul,derivative_neg,derivative_C,derivative_pow,C_eq_natCast] at hz'
  have hd := h.shift_two
  rw [he] at hd
  apply mul_left_cancel₀ hb
  unfold v at hz hz'
  linear_combination -t^2*hd + 2*A*t*hz' - (2*A*derivative t+5*derivative A*t)*hz

variable [CharZero K]

theorem tangent (hb : b ≠ 0) (hu : u ≠ 0) (he : derivative c = C u*b)
    (hz : b.eval z = 0) : (derivative b).eval z = 2*u*A.eval z := by
  have hn := (h.regular hb hu he hz).1
  let t := U A b u
  have ht : H A b c = b*t := by unfold H t U; rw [he]; ring
  have ht₀ : t.eval z = 4*u*(A.eval z)^2-2*A.eval z*(derivative b).eval z := by
    norm_num [t,U,hz]
  by_cases he₀ : t.eval z = 0
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) hn)
    rw [he₀] at ht₀
    linear_combination ht₀
  have hc := h.cubic hb ht
  have h₁ := congrArg (eval z) hc
  norm_num [hz,he₀] at h₁
  have h₂ := congrArg (eval z) h.top
  norm_num [h₁] at h₂
  have h₃ := congrArg (eval z) (congrArg derivative hc)
  simp only [derivative_mul,derivative_ofNat,derivative_C,eval_mul,eval_add,eval_sub,
    eval_C,eval_pow,eval_ofNat,hz,h₁,zero_mul,mul_zero,add_zero,zero_add] at h₃
  have he' : (t.eval z + 2*A.eval z*(derivative b).eval z)^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K) ≠ 0)
      (mul_ne_zero h.source he₀))
    linear_combination 2*A.eval z*h₃ - 3*(t.eval z)^3*h₂
  have hh := sq_eq_zero_iff.mp he'
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:K) ≠ 0) hu)
    (pow_ne_zero 2 hn) (by linear_combination hh-ht₀)).elim

theorem rigidity [IsAlgClosed K] (ha : A.natDegree < b.natDegree)
    (hd : c.natDegree = b.natDegree+1) :
    ∃ u : K, u ≠ 0 ∧ derivative c = C u*b ∧ derivative b = 2*C u*A := by
  have hb : b ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < b.natDegree)
  have hc : derivative c ≠ 0 := fun e => by have := derivative_eq_zero.mp e; omega
  obtain ⟨u,hu,he⟩ := h.proportional hb hc (by rw [natDegree_derivative]; omega)
  refine ⟨u,hu,he,?_⟩
  by_contra hn
  have hv : b ∣ derivative b-2*C u*A := by
    apply GD.dvd_of_orders hb
    intro x
    by_cases hz : b.eval x = 0
    · rw [(h.regular hb hu he hz).2]
      exact (rootMultiplicity_pos (sub_ne_zero.mpr hn)).mpr
        (by norm_num [IsRoot,h.tangent hb hu he hz])
    rw [rootMultiplicity_eq_zero hz]; omega
  have hh := (natDegree_le_of_dvd hv (sub_ne_zero.mpr hn)).trans (natDegree_sub_le _ _)
  have hl : (2*C u*A).natDegree ≤ A.natDegree := by
    have := natDegree_mul_le (p := (2:Polynomial K)) (q := C u)
    refine natDegree_mul_le.trans ?_
    norm_num at this
    omega
  rw [natDegree_derivative] at hh
  omega

end Rows
end J2.QuadraticCubic
