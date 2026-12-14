module

public import J2.TwoFiftyFive.Triple.System

/-! # The differential equation for the surviving pair of quartics -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial

variable {R : Type*} [CommRing R]

def quart (a b c e : R) : Polynomial R :=
  X^4+C e * X^3+C a * X^2+C b*X+C c

def cubicShift (t : R) : Polynomial R := (1+C t*X)^3

theorem as_quart {T : Polynomial R} (h : T.Monic) (hd : T.natDegree = 4) :
    T = quart (T.coeff 2) (T.coeff 1) (T.coeff 0) (T.coeff 3) := by
  have hm := h.coeff_natDegree
  rw [hd] at hm
  conv_lhs => rw [as_sum_range_C_mul_X_pow' T (show T.natDegree < 5 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hm,map_one,quart]
  ring

theorem as_linear {D : Polynomial R} (h : D.Monic) (hd : D.natDegree = 1) :
    D = X+C (D.coeff 0) := by
  have hm := h.coeff_natDegree
  rw [hd] at hm
  conv_lhs => rw [as_sum_range_C_mul_X_pow' D (show D.natDegree < 2 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hm,map_one]
  ring

theorem as_one {L : Polynomial R} (h : L.Monic) (hd : L.natDegree = 0) :
    L = 1 := by
  rw [eq_C_of_natDegree_eq_zero hd,← hd,h.coeff_natDegree,map_one]

theorem deriv_quart (a b c e : R) :
    derivative (quart a b c e) = 4*X^3+3*C e*X^2+2*C a*X+C b := by
  simp [quart,derivative_mul,map_ofNat]
  ring

variable [CharP R 11]

set_option maxHeartbeats 800000 in
theorem quart_clock (a b c d e f g h : R) :
    bracket (quart a b c 0) (X+C d) 1 (quart f g h e) =
      C (-4*b*d*h - 5*c*d*g + 3*c*h) +
      C (3*a*d*h + 2*b*d*g - b*h + c*d*f - 2*c*g)*X +
      C (-2*a*d*g - 5*a*h - 3*b*d*f + 5*b*g - 4*c*d*e + 4*c*f)*X^2 +
      C (4*a*d*f + a*g + 3*b*d*e + 2*c*d - c*e - 5*d*h)*X^3 +
      C (-a*d*e - 4*a*f - 2*b*d - 5*b*e + 5*c + d*g - 2*h)*X^4 +
      C (5*a*d + 2*a*e + b - 4*d*f + 4*g)*X^5 +
      C (-3*a + 2*d*e - f)*X^6 +
      C (-3*d + 5*e)*X^7 := by
  rw [bracket,deriv_quart,deriv_quart,derivative_add,derivative_X,derivative_C,derivative_one]
  simp only [quart,map_mul,map_ofNat,map_add,map_zero,map_sub,map_neg]
  grind only

structure Equations (a b c d e f g h t u : R) : Prop where
  w0 : -4*b*d*h - 5*c*d*g + 3*c*h = u
  w1 : 3*a*d*h + 2*b*d*g - b*h + c*d*f - 2*c*g = -3*u*t
  w2 : -2*a*d*g - 5*a*h - 3*b*d*f + 5*b*g - 4*c*d*e + 4*c*f = 6*u*t^2
  w3 : 4*a*d*f + a*g + 3*b*d*e + 2*c*d - c*e - 5*d*h = -10*u*t^3
  w4 : -a*d*e - 4*a*f - 2*b*d - 5*b*e + 5*c + d*g - 2*h = 0
  w5 : 5*a*d + 2*a*e + b - 4*d*f + 4*g = 0
  w6 : -3*a + 2*d*e - f = 0
  w7 : -3*d + 5*e = 0

theorem isolate_shift {W : Polynomial R} {u t : R}
    (ht : t^4 = 0) (hw : W*cubicShift t = C u) :
    W = C u + C (-3*u*t)*X + C (6*u*t^2)*X^2 + C (-10*u*t^3)*X^3 := by
  let H : Polynomial R := 1-3*C t*X+6*C t^2*X^2-10*C t^3*X^3
  have hn : C t^4 = (0 : Polynomial R) := by rw [← map_pow,ht,map_zero]
  have hh : cubicShift t * H = 1 := by
    unfold cubicShift H
    clear hw
    grind only
  calc
    W = W*cubicShift t*H := by rw [mul_assoc,hh,mul_one]
    _ = _ := by
      rw [hw]
      simp only [H,map_mul,map_ofNat,map_neg,map_pow]
      ring

set_option maxHeartbeats 1000000 in
theorem equations {a b c d e f g h t u : R}
    (ht : t^4 = 0)
    (hw : bracket (quart a b c 0) (X+C d) 1 (quart f g h e)*cubicShift t = C u) :
    Equations a b c d e f g h t u := by
  have he := isolate_shift ht hw
  rw [quart_clock] at he
  have hc (i : ℕ) := congrArg (fun p : Polynomial R => p.coeff i) he
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at hc
  constructor
  · simpa using hc 0
  · simpa using hc 1
  · simpa using hc 2
  · simpa using hc 3
  · simpa using hc 4
  · simpa using hc 5
  · simpa using hc 6
  · simpa using hc 7

theorem residue_quart {F : Type*} [Field F] [CharP F 11] {c e f g h u : F}
    (hu : u ≠ 0)
    (hw : bracket (quart 0 0 c 0) X 1 (quart f g h e) = C u) :
    c ≠ 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 8*c := by
  have he : Equations 0 0 c 0 e f g h 0 u := equations (by norm_num) (by simpa [cubicShift])
  obtain ⟨h₀,h₁,_,_,h₄,_,h₆,h₇⟩ := he
  have hc : c ≠ 0 := by intro hz; simp [hz,hu.symm] at h₀
  refine ⟨hc,?_,?_,?_,?_⟩
  · grind only
  · grind only
  · apply mul_left_cancel₀ hc
    grind only
  · grind only

end J2.TwoFiftyFive.Triple
