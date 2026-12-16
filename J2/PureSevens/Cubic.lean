module

public import J2.PureSevens.Angle

/-! # A cubic for the trace of the cubed amplitude ratio -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
  {a b c d e u v w r s t z J x y p q : K}

def node (t : K) := -136*t^3+663*t^2-2262*t+2015

def productAt (t : K) := (17*t^2+442*t-403)/612

def trace₁ (t : K) := (2855864*t^2-1851113*t-1795135)/49392

def trace₃ (t : K) :=
  (-75415015434391336*t^2+413233138806660667*t-391019378688040355)/2951578112

def target (z : K) :=
  155568095557812224*z^3 - 82107988011700512787064832*z^2 +
  13808575008174032742375865442574915*z - 493582067044488163877973007634966150

theorem roots (h₁ : -13-18*e+17*t = 0)
    (h₂ : 31*e-4*t+e*t-34*q = 0)
    (h₃ : -14*e*t+21*q+16*e*q = 0) : q = productAt t ∧ node t = 0 := by
  obtain rfl : e = (17*t-13)/18 := by linear_combination -h₁/18
  have hq : q = productAt t := by unfold productAt; linear_combination -h₂/34
  rw [hq] at h₃
  unfold productAt at h₃
  refine ⟨hq,?_⟩
  unfold node
  linear_combination -324*h₃

set_option maxHeartbeats 700000 in
theorem first_trace (h : node t = 0) (hq : q = productAt t) :
    (trace₁ t+2)*(q^3*(q-t+1)) = (t^4-4*t^2*q+2*q^2-t^3+3*t*q)^2 := by
  subst q
  unfold productAt trace₁
  unfold node at h
  linear_combination
    (-20999*t^7/82959593472 - 1516691*t^6/82959593472 + 2564562335*t^5/470104363008 -
      28887925727*t^4/1410313089024 + 645654007115*t^3/23975322513408 -
      103681041971*t^2/7991774171136 - 90542530273*t/407580482727936 +
      525283164107/407580482727936)*h

theorem third_trace (h : node t = 0) : trace₃ t = (trace₁ t)^3-3*trace₁ t := by
  unfold trace₃ trace₁
  unfold node at h
  linear_combination
    (2676046671206711*t^3/1882737888192 + 10456067113950161*t^2/2510317184256 -
      169650273558265027*t/40165074948096 - 7919207649497745271/120495224844288)*h

theorem equation (h : node t = 0) : target (trace₃ t) = 0 := by
  unfold trace₃ target
  unfold node at h
  linear_combination
    (49278172155805358148865771717323521775174874189*t^3/2582630848 -
      2279285615043112435875273935961768640443672464223*t^2/10330523392 +
      168037571421499636939730589370070540333371496222157*t/165288374272 -
      297934840428128161117032907432011586356749940719885/165288374272)*h

omit [CharZero K] in
theorem cube (h : (z+2)*(x*y) = (x+y)^2) :
    x^3*y^3*(z^3-3*z) = x^6+y^6 := by
  linear_combination (x^2*y^2*z^2+x*y*z*(x^2+y^2)+(x^2+y^2)^2-3*x^2*y^2)*h

def light (x : K) := x^3*(x-1)

theorem positions (h : node (a+b) = 0) (hq : a*b = productAt (a+b)) :
    light a^3*light b^3*trace₃ (a+b) = light a^6+light b^6 := by
  rw [third_trace h]
  apply cube
  rw [show light a*light b = (a*b)^3*(a*b-(a+b)+1) by unfold light; ring,first_trace h hq]
  unfold light
  ring

end J2.PureSevens
