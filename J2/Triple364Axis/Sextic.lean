module

public import J2.Triple364Axis.ClockFour
public import J2.Check.HornerRoot

/-! # Eliminating the two clock coefficients of the normalized positions -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {p e d t s a b c u v w l x z : K}
open Check.Horner

def sextic : List ℤ := [14110,-48600,67770,-48921,19683,-4455,495]
def prodNum : List ℤ := [-13005,35265,-36877,18819,-4950,660]
def posNum : List ℤ := [33376270,-358990650,531673740,-300851847,76925376,-9146115]

theorem FourRows.solve (h : FourRows s p 1 u v) :
    val s sextic = 0 ∧ p = val s prodNum/1029 := by
  have hu := h.top
  have hv : 49*v = 15-27*s+63*p+9*s^2 := by
    linear_combination 7/2*h.next+(5-s)*hu
  let A := 126*s-189
  let B := 85-135*s+27*s^2+15*s^3
  let D := 3*s^2-9*s-9
  have hg : A*p-B = 0 := by
    unfold A B
    linear_combination (49*h.low-7*(s-11*p)*hu+(17+5*s)*hv)/3
  have hh : 21*p^2+D*p-6*s^3-10*s+18*s^2 = 0 := by
    unfold D
    linear_combination (-49*h.last+56*p*hu+(8*s-4*p)*hv)/12
  have hs : val s sextic = 0 := by
    norm_num [sextic,val]
    unfold A B D at *
    linear_combination ((126*s-189)^2*hh-(21*((126*s-189)*p+(85-135*s+27*s^2+15*s^3))+
      (3*s^2-9*s-9)*(126*s-189))*hg)/21
  refine ⟨hs,?_⟩
  have hn : 6*s-9 ≠ 0 := by
    intro ha
    have he : s = 3/2 := by linear_combination ha/6
    rw [he] at hs
    norm_num [sextic,val] at hs
  norm_num [prodNum,sextic,val] at hs ⊢
  apply mul_left_cancel₀ hn
  unfold A B at hg
  linear_combination (49*hg-8*hs)/1029

end J2.Triple364Axis
