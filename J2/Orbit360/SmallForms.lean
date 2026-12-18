module

public import J2.Orbit360.Obstruction
public import J2.Check.Lanes.Form
public import J2.Check.Lanes.Bezout

/-! # The two finite residue-field systems -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Check.Lanes

namespace Fibre
open Board Check.Lanes Check.Lanes.Form
variable {K : Type*} [Field K] {z y u v w : K}

def cycle (y : K) := y^3+2*y^2+12*y+15

def k00 (y : K) := 10+18*y+12*y^2
def k01 (y : K) := 5+6*y+2*y^2
def k02 (y : K) := 5+14*y+5*y^2
def k10 (y : K) := 9+17*y+12*y^2
def k11 (y : K) := 9+8*y+11*y^2
def k12 (y : K) := 1+13*y+15*y^2
def k20 (y : K) := 6+7*y+7*y^2
def k21 (y : K) := 1*y+1*y^2
def k22 (y : K) := 10+11*y+11*y^2
def k30 (y : K) := 6+10*y+11*y^2
def k31 (y : K) := 7+9*y+16*y^2
def k32 (y : K) := 12+11*y^2

def m2 (y u v w : K) := k10 y*u+k11 y*v+k12 y*w
def m3 (y u v w : K) := k20 y*u+k21 y*v+k22 y*w
def m4 (y u v w : K) := k30 y*u+k31 y*v+k32 y*w

def terminal (z : Form) : Form := 2*power z 4 + 4*power z 3 + 15*power z 2 + 16*z + 8
def source (z : Form) : Form := 4*power z 2 + 17*power z 3
def cub (y : Form) : Form := power y 3+2*power y 2+12*y+15

def last (z a b c d u v w : Form) :=
  w +
  d*(2+13*z+11*power z 2+12*power z 3) +
  power u 2*(14+13*z+3*power z 2+4*power z 3) +
  a*v*(12+5*z+6*power z 2) +
  b*u*(9+18*z+5*power z 2+7*power z 3) +
  a*c*(15+8*z+6*power z 2+17*power z 3) +
  power b 2*(7+7*z+8*power z 2+18*power z 3) +
  power a 2*u*(4+5*z+11*power z 3) +
  power a 2*b*(14+13*z+power z 2+17*power z 3) +
  power a 4*(10+12*z+5*power z 2+2*power z 3)

def f00 (y : Form) := 10+18*y+12*power y 2
def f01 (y : Form) := 5+6*y+2*power y 2
def f02 (y : Form) := 5+14*y+5*power y 2
def f10 (y : Form) := 9+17*y+12*power y 2
def f11 (y : Form) := 9+8*y+11*power y 2
def f12 (y : Form) := 1+13*y+15*power y 2
def f20 (y : Form) := 6+7*y+7*power y 2
def f21 (y : Form) := 1*y+1*power y 2
def f22 (y : Form) := 10+11*y+11*power y 2
def f30 (y : Form) := 6+10*y+11*power y 2
def f31 (y : Form) := 7+9*y+16*power y 2
def f32 (y : Form) := 12+11*power y 2

def M2 (y u v w : Form) := f10 y*u+f11 y*v+f12 y*w
def M3 (y u v w : Form) := f20 y*u+f21 y*v+f22 y*w
def M4 (y u v w : Form) := f30 y*u+f31 y*v+f32 y*w

def lone (z u : Form) : List Form :=
  [12*power u 3-source z,terminal z,last z (-1) 0 0 0 u u u]

def trio (z y u v w : Form) : List Form := [
  12*power u 3-source z*f00 y,12*power v 3-source z*f01 y,12*power w 3-source z*f02 y,
  cub y,terminal z,last z 16 9 14 0 (M2 y u v w) (M3 y u v w) (M4 y u v w)]

def oneSite := lone .fst (.input 0)
def threeSites := trio .fst .snd (.input 0) (.input 1) (.input 2)

def check (forms : List Form) (cs : List Codes) :=
  bezout 19 (forms.map (compile 19)) cs

theorem check_sound [CharP K 19] {forms : List Form} {cs : List Codes} (e : Env K)
    (he : ∀ f ∈ forms, Form.eval e f = 0) (hc : check forms cs = true) : False := by
  refine bezout_false (σ := e.assign) (x := e.x) (y := e.y)
    (by decide : 19 ≤ 256) (fs := forms.map (compile 19)) ?_ hc
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  rw [← he f hf]
  exact Form.sound e (by decide : 0 < 19) f

end Fibre

end J2.Orbit360
