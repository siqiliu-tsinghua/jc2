module

public import J2.ThreeNinetyOne.FourResultant

/-! # Reduction of the two quartics at the quadruple points -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.FourPair
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {x y b c t d e f h : K}

/-- The coefficients of the degree-eight form in the basis at the
two quadruple roots. The constant term of each quartic is one. -/
structure System (x b c t d e f h : K) : Prop where
  one : 13*x+8*d+112 = 0
  two : 7*x*d+12*b+2*e-392 = 0
  three : x*e+6*b*d+11*c-4*f+784 = 0
  four : -5*x*f+5*c*d+10*t-980-10*h = 0
  five : -11*x*h-6*b*f-c*e+4*d*t+784 = 0
  six : -12*b*h-7*c*f-2*e*t-392 = 0
  seven : -13*c*h-8*f*t+112 = 0
  eight : t*h = -1

def row (x : K) := 91*x^2+784*x+3136

def den (t x : K) := 13*(1+t^2)*x+112*t^2
def num (t x : K) := 16*t^2-1568*t-112*x+16

structure Reduced (t x y b : K) : Prop where
  mid : den t x*y = num t x
  low : 96*(1+t^2)*b-t^2*row x-t*row y = 0
  lhs : (-252*t*x-1344*t)*b+(176*t^2-104)*y+t*x*row x+12544*t-896 = 0
  rhs : (96*t^2*y-156*y-1344)*b-t^2*row x*y-104*t^2*x-896*t^2+12544*t+176*x = 0

theorem reduce_rows (s : System x b (t*y) t d e f h) : Reduced t x y b := by
  have hd : 8*d = -13*x-112 := by linear_combination s.one
  have hf : 8*f*t = 13*y+112 := by linear_combination -s.seven-13*y*s.eight
  have he : 96*b+16*e = row x := by
    unfold row
    linear_combination 8*s.two-7*x*hd
  constructor
  · unfold den num
    linear_combination -8*t*s.four/5 - x*hf + t^2*y*hd - 16*s.eight
  · have hr : 96*b-16*t^2*e = t*row y := by
      unfold row
      linear_combination 8*t*s.six+96*b*s.eight+7*t*y*hf
    linear_combination hr+t^2*he
  · linear_combination 16*t*s.three - t*x*he - 12*t*b*hd + 8*hf
  · linear_combination 16*t*s.five+176*x*s.eight+12*b*hf+t^2*y*he-8*t^2*hd

def p₀ (t x : K) := -(t^2*row x*den t x^2) -
  t*(91*num t x^2+784*num t x*den t x+3136*den t x^2)

def g₀ (t x : K) := (176*t^2-104)*num t x + (t*x*row x+12544*t-896)*den t x

def h₀ (t x : K) := -(t^2*row x*num t x) +
  (-104*t^2*x-896*t^2+12544*t+176*x)*den t x

def h₁ (t x : K) := (96*t^2-156)*num t x -1344*den t x

set_option maxHeartbeats 2000000 in
theorem Reduced.elim (s : Reduced t x y b) : Check.Horner.val t constraint = 0 := by
  have hp : 96*(1+t^2)*b*den t x^2 + p₀ t x = 0 := by
    rw [p₀,← s.mid]
    have h' := s.low
    unfold row at *
    linear_combination den t x^2*h'
  have hg : (-252*t*x-1344*t)*b*den t x + g₀ t x = 0 := by
    rw [g₀,← s.mid]
    linear_combination den t x*s.lhs
  have hh : h₁ t x*b+h₀ t x = 0 := by
    rw [h₁,h₀,← s.mid]
    linear_combination den t x*s.rhs
  have hu : 96*(1+t^2)*den t x*g₀ t x - (-252*t*x-1344*t)*p₀ t x = 0 := by
    linear_combination 96*(1+t^2)*den t x*hg-(-252*t*x-1344*t)*hp
  have hv : (-252*t*x-1344*t)*den t x*h₀ t x - h₁ t x*g₀ t x = 0 := by
    linear_combination (-252*t*x-1344*t)*den t x*hh-h₁ t x*hg
  apply consequence (x := x)
  · unfold p₀ g₀ den num row at hu
    unfold upper
    linear_combination hu/12
  · unfold g₀ h₀ h₁ den num row at hv
    unfold lower
    linear_combination hv/96

theorem System.elim (s : System x b c t d e f h) : Check.Horner.val t constraint = 0 := by
  have ht : t ≠ 0 := by intro he; have := s.eight; simp [he] at this
  apply Reduced.elim (x := x) (b := b) (y := c/t)
  apply reduce_rows (d := d) (e := e) (f := f) (h := h)
  rwa [mul_div_cancel₀ _ ht]

end J2.ThreeNinetyOne.FourPair
