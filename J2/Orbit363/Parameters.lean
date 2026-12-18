module

public import J2.Orbit363.Clock
public import J2.Orbit363.Position

/-! # Two homogeneous position equations from the five compressed coefficients -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {f A B T R S : K[X]} {z t u a b y J ν Λ μ w : K}
open GD


private def x₄ (a b y l d : K) := -3*a*l+4*b*l-11*d-24*y*l

private def x₃ (a b y l d e : K) :=
  -a*b*l+8*a*d+27*a*y*l+15*b*d+20*b*y*l-13*d*y-22*e

private def x₂ (a b y l d e : K) :=
  -12*a*b*d-23*a*b*y*l+16*a*d*y+19*a*e+9*b*d*y+26*b*e-2*e*y

private def x₁ (a b y d e : K) :=
  -12*a*b*d*y-23*a*b*e+5*a*e*y-2*b*e*y

set_option maxHeartbeats 800000 in
private theorem expand_clock (a b y l d e : K) :
    clockOp a b y (C e+C d*X+C l*X^2) =
      C (x₄ a b y l d)*X^4+C (x₃ a b y l d e)*X^3+C (x₂ a b y l d e)*X^2+
        C (x₁ a b y d e)*X-C (a*b*e*y) := by
  simp only [clockOp,clockCubic,quad,x₄,x₃,x₂,x₁,map_add,map_sub,map_mul,map_neg,map_ofNat,
    derivative_mul,derivative_C,derivative_X,derivative_pow,Nat.cast_ofNat,Nat.reduceSub]
  ring

variable [CharZero K]

private theorem coefficients (hd : T.natDegree ≤ 2) (he : 4*clockOp a b y T+1 = 0) :
    ∃ l d e, 4*a*b*e*y = 1 ∧ x₄ a b y l d = 0 ∧ x₃ a b y l d e = 0 ∧
      x₂ a b y l d e = 0 ∧ x₁ a b y d e = 0 := by
  have ht : T = C (T.coeff 0)+C (T.coeff 1)*X+C (T.coeff 2)*X^2 := by
    simpa [Finset.sum_range_succ] using T.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  rw [ht,expand_clock] at he
  have hc (i : ℕ) := congrArg (fun f : K[X] => f.coeff i) he
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  have h₃ := hc 3
  have h₄ := hc 4
  norm_num [coeff_ofNat_mul,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_one] at h₀ h₁ h₂ h₃ h₄
  exact ⟨T.coeff 2,T.coeff 1,T.coeff 0,by linear_combination -h₀,h₄,h₃,h₂,h₁⟩

set_option maxHeartbeats 700000 in
theorem parameters (hd : T.natDegree ≤ 2) (he : 4*clockOp a b y T+1 = 0) : Position a b y := by
  obtain ⟨l,d,e,h₀,h₄,h₃,h₂,h₁⟩ := coefficients hd he
  unfold x₄ at h₄
  unfold x₃ at h₃
  unfold x₂ at h₂
  unfold x₁ at h₁
  have hd' : d = -(3*a-4*b+24*y)*l/11 := by linear_combination -h₄/11
  rw [hd'] at h₃ h₂ h₁
  have he' : e = 6*(-2*a^2-2*a*b+12*a*y+5*b^2-16*b*y+26*y^2)*l/121 := by
    linear_combination -h₃/22
  have hn : l ≠ 0 := by
    intro hl
    simp [he',hl] at h₀
  rw [he'] at h₂ h₁
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination 121*h₁/6
  apply mul_left_cancel₀ hn
  linear_combination -121*h₂/6

theorem Mixed.position [IsAlgClosed K] (e : Mixed f A z t u) (h : Clock 7 11 f S 1) :
    Position (t^4) u (z^4) := by
  obtain ⟨T,hd,he⟩ := e.compressed h
  exact parameters hd he

end J2.Orbit363
