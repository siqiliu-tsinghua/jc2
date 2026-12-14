module

public import J2.TwoFiftyTwo.Spectrum.Grid

/-! # The seven equations of weight fourteen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e J : K}
    {σ : ℕ → K} {i j : ℕ}

namespace Pair
variable (h : Pair P Q a c d e J)
include h

theorem top0 :
    5*entry P 0 5*entry Q 1 10 - 12*entry P 1 3*entry Q 0 12 = 0 := by
  have hh := h.solution 1 15
  rw [show system 1 15 = [(slot 0 0 5,slot 1 1 10,5),(slot 0 1 3,slot 1 0 12,-12)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top1 :
    10*entry P 0 5*entry Q 2 8 - 7*entry P 1 3*entry Q 1 10 - 24*entry P 2 1*entry Q 0 12 = 0 := by
  have hh := h.solution 2 13
  rw [show system 2 13 = [(slot 0 0 5,slot 1 2 8,10),(slot 0 1 3,slot 1 1 10,-7),(slot 0 2 1,slot 1 0 12,-24)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top2 :
    15*entry P 0 5*entry Q 3 6 - 2*entry P 1 3*entry Q 2 8 - 19*entry P 2 1*entry Q 1 10 = 0 := by
  have hh := h.solution 3 11
  rw [show system 3 11 = [(slot 0 0 5,slot 1 3 6,15),(slot 0 1 3,slot 1 2 8,-2),(slot 0 2 1,slot 1 1 10,-19)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top3 :
    20*entry P 0 5*entry Q 4 4 + 3*entry P 1 3*entry Q 3 6 - 14*entry P 2 1*entry Q 2 8 = 0 := by
  have hh := h.solution 4 9
  rw [show system 4 9 = [(slot 0 0 5,slot 1 4 4,20),(slot 0 1 3,slot 1 3 6,3),(slot 0 2 1,slot 1 2 8,-14)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top4 :
    25*entry P 0 5*entry Q 5 2 + 8*entry P 1 3*entry Q 4 4 - 9*entry P 2 1*entry Q 3 6 = 0 := by
  have hh := h.solution 5 7
  rw [show system 5 7 = [(slot 0 0 5,slot 1 5 2,25),(slot 0 1 3,slot 1 4 4,8),(slot 0 2 1,slot 1 3 6,-9)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top5 :
    13*entry P 1 3*entry Q 5 2 - 4*entry P 2 1*entry Q 4 4 = 0 := by
  have hh := h.solution 6 5
  rw [show system 6 5 = [(slot 0 1 3,slot 1 5 2,13),(slot 0 2 1,slot 1 4 4,-4)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q] at hh
  norm_num at hh
  linear_combination hh

theorem top6 :
    entry P 2 1*entry Q 5 2 + J = 0 := by
  have hh := h.solution 7 3
  rw [show system 7 3 = [(slot 0 2 1,slot 1 5 2,1),(jacobian,1,1)] by
    decide +kernel] at hh
  simp (disch := decide) only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    read_p,read_q,read_jacobian,value_one] at hh
  norm_num at hh
  linear_combination hh

theorem last : entry Q 5 2 ≠ 0 := fun hv => by
  have := h.top6
  rw [hv,mul_zero,zero_add] at this
  exact h.jn this

variable [CharZero K]

theorem first : entry Q 0 12 ≠ 0 := by
  intro hz
  have h₁ := h.top0
  have h₂ := h.top1
  have h₃ := h.top2
  have h₄ := h.top3
  have h₅ := h.top4
  simp [hz,h.tip] at h₁
  simp [hz,h₁,h.tip] at h₂
  simp [h₁,h₂,h.tip] at h₃
  simp [h₂,h₃,h.tip] at h₄
  simp [h₃,h₄,h.tip,h.last] at h₅

theorem middle : entry P 1 3 ≠ 0 := by
  intro hz
  have h₁ := h.top0
  have h₃ := h.top2
  have h₅ := h.top4
  simp [hz,h.tip] at h₁
  simp [hz,h₁,h.tip] at h₃
  simp [hz,h₃,h.tip,h.last] at h₅

end Pair

end J2.TwoFiftyTwo.Spectrum
