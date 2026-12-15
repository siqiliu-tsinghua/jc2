module

public import J2.ElevenThird.Residual

/-! # Certifying the cubic expression with packed Euler derivatives -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Check.Filtered GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


local notation "rep" => Check.Filtered.row

namespace Face

def first (r : Face) : Form :=
  7*Form.data 28 r.N*Form.radial 12 r.P-2*Form.radial 28 r.N*Form.data 12 r.P

def second (r : Face) : Form :=
  7*(2*(Form.radial 12 r.A*Form.data 28 r.H)-Form.data 12 r.A*Form.radial 28 r.H)

def checkAux (r : Face) (y : Code) :=
  Form.check 29 1 0 (Form.data 40 y-(r.first+3*r.second))

def lo (r : Face) : Form :=
  r.first + r.second + 14*Form.mono 2*shiftForm*Form.radial 12 r.A

def hi (r : Face) (y : Code) : Form :=
  7*Form.data 28 r.N*(Form.radial 40 y-3*Form.data 40 y) -
    Form.radial 28 r.N*Form.data 40 y + 294*Form.mono 5*shiftForm*Form.radial 12 r.P

def value (r : Face) (y : Code) : Form :=
  let f := Form.data 12 r.A
  let p := Form.data 12 r.P
  5*(9*f.power 2*r.hi y-63*Form.mono 3*f*p*r.lo+196*Form.mono 6*p.power 3)

def image (r : Face) (w : Code) : Form :=
  let f := Form.data 12 r.A
  Form.mono 3*f.power 2*(5*(Form.radial 12 r.A*Form.data 53 w) -
    3*(f*Form.radial 53 w))

variable {r : Face} {e : Point K} {y w : Code}

theorem first_run (e : Point K) (r : Face) :
    Form.run e r.first = double (rep e 12 r.P) (rep e 28 r.N) := by
  simp only [first,Form.run_mul,Form.run_sub,Form.run_radial,Form.run_data,Test.run_lit,
    double,GD.radial]

theorem second_run (e : Point K) (r : Face) :
    Form.run e r.second = correction (rep e 12 r.A) (rep e 28 r.H) := by
  simp only [second,Form.run_mul,Form.run_sub,Form.run_radial,Form.run_data,Test.run_lit,
    correction,theta,GD.radial]
  norm_num

theorem image_run (e : Point K) (r : Face) (w : Code) :
    Form.run e (r.image w) = column (rep e 12 r.A) (rep e 53 w) := by
  simp only [image,Form.run_mul,Form.run_sub,Form.run_power,Form.run_mono,Form.run_radial,
    Form.run_data,Test.run_lit,column,theta,GD.radial]
  norm_num

theorem lo_run (r : Face) (hd : Form.run e shiftForm = C d) :
    Form.run e r.lo = lower (rep e 12 r.A) (rep e 12 r.P) (rep e 28 r.N) (rep e 28 r.H) 0 d := by
  simp only [lo,Form.run_mul,Form.run_add,Form.run_radial,Form.run_mono,Test.run_lit,
    first_run,second_run,hd,lower,map_zero]
  ring

theorem hi_run [CharP K 29] (hz : e.z^1 = 0) (hd : Form.run e shiftForm = C d)
    (hh : r.checkAux y = true) :
    Form.run e (r.hi y) = upper (rep e 12 r.A) (rep e 12 r.P) (rep e 28 r.N)
      (rep e 28 r.H) 0 d := by
  have he := Form.eq_zero (by decide : 0 < 29) (by decide) hz hh
  rw [Form.run_sub,Form.run_data,sub_eq_zero,Form.run_add,first_run,Form.run_mul,
    Test.run_lit,second_run] at he
  simp only [hi,Form.run_mul,Form.run_add,Form.run_sub,Form.run_radial,Form.run_data,
    Form.run_mono,Test.run_lit,hd,he,upper,lift,offset,GD.radial,map_zero]
  ring

theorem value_run [CharP K 29] (hz : e.z^1 = 0) (hd : Form.run e shiftForm = C d)
    (hh : r.checkAux y = true) :
    Form.run e (r.value y) = 5*target (rep e 12 r.A) (rep e 12 r.P) (rep e 28 r.N)
      (rep e 28 r.H) 0 d := by
  simp only [value,Form.run_mul,Form.run_add,Form.run_sub,Form.run_power,Form.run_data,
    Form.run_mono,Test.run_lit,hi_run hz hd hh,lo_run r hd,target,delta,map_zero,zero_mul,add_zero]

end Face

end J2.ElevenThird
