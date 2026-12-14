module

public import J2.Seventeen.Triple

/-! # Square-root coefficients for the square family -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {a b : K} {s : K[X]}

set_option maxHeartbeats 800000 in
theorem square_input (a b : K) :
    (cubeBase a b^3).coeff 1 = -a ∧
    (cubeBase a b^3).coeff 2 = a^2-b ∧
    (cubeBase a b^3).coeff 3 = -a^3+2*a*b ∧
    (cubeBase a b^3).coeff 4 = a^4-3*a^2*b-2*b^2 ∧
    (cubeBase a b^3).coeff 5 = -a^5-3*a^3*b-a*b^2 ∧
    (cubeBase a b^3).coeff 6 = a^6+2*a^4*b+2*a^2*b^2+b^3 ∧
    (cubeBase a b^3).coeff 7 = -a^5*b-a^3*b^2+3*a*b^3 ∧
    (cubeBase a b^3).coeff 8 = -2*a^4*b^2+3*a^2*b^3 := by
  rw [pow_succ,sq]
  simp only [convolution]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd]
  simp only [cubeBase,coeff_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
  norm_num
  all_goals grind

set_option maxHeartbeats 800000 in
theorem square_rows (h0 : s.coeff 0 = 1) (h : Agree 9 (s^2) (cubeBase a b^3)) :
    s.coeff 6 = 3*b^3 ∧
    s.coeff 7 = 0 ∧
    s.coeff 8 = 3*b^4 := by
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8⟩ := square_input a b
  have h1 := (h.coeff (by decide : 1 < 9)).trans v1
  have h2 := (h.coeff (by decide : 2 < 9)).trans v2
  have h3 := (h.coeff (by decide : 3 < 9)).trans v3
  have h4 := (h.coeff (by decide : 4 < 9)).trans v4
  have h5 := (h.coeff (by decide : 5 < 9)).trans v5
  have h6 := (h.coeff (by decide : 6 < 9)).trans v6
  have h7 := (h.coeff (by decide : 7 < 9)).trans v7
  have h8 := (h.coeff (by decide : 8 < 9)).trans v8
  simp only [show s^2 = s*s by ring,convolution] at h1 h2 h3 h4 h5 h6 h7 h8
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.reduceAdd,
    h0] at h1 h2 h3 h4 h5 h6 h7 h8
  have e1 : s.coeff 1 = 3*a := by
    clear * - h1
    grind
  have e2 : s.coeff 2 = 3*a^2+3*b := by
    rw [e1] at h2
    clear * - h2
    grind
  have e3 : s.coeff 3 = a^3-a*b := by
    rw [e1,e2] at h3
    clear * - h3
    grind
  have e4 : s.coeff 4 = 3*a^2*b-2*b^2 := by
    rw [e1,e2,e3] at h4
    clear * - h4
    grind
  have e5 : s.coeff 5 = -2*a*b^2 := by
    rw [e1,e2,e3,e4] at h5
    clear * - h5
    grind
  have e6 : s.coeff 6 = 3*b^3 := by
    rw [e1,e2,e3,e4,e5] at h6
    clear * - h6
    grind
  have e7 : s.coeff 7 = 0 := by
    rw [e1,e2,e3,e4,e5,e6] at h7
    clear * - h7
    grind
  have e8 : s.coeff 8 = 3*b^4 := by
    rw [e1,e2,e3,e4,e5,e6,e7] at h8
    clear * - h8
    grind
  exact ⟨e6,e7,e8⟩

end J2.Seventeen
