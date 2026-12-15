module

public import J2.ElevenFive.Compare
public import J2.Check.Filtered.Readout

/-! # Checking all six residual quadrics in a single polynomial calculation -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good Check.Filtered

variable {R S : Type*} [CommRing R] [CommRing S]
    {f g p N Z W : R[X]} {c d a b : R} {i j k m n : ℕ}

structure Test where
  F : Code
  N : Code
  P : Code
  Z : Code
  W : Code
  Y : Code

structure Corrections where
  first : Code
  low : Code
  center : Code

structure Params where
  u : Form
  a : Form
  c : Form
  d : Form
  modulus : Form

namespace Test

local notation "rep" => Check.Filtered.row

def first (t : Test) : Form :=
  3*(Form.data 11 t.F * .radial 25 t.N) - 7*(Form.radial 11 t.F * .data 25 t.N)
    -7*(Form.mono 25 * .data 12 t.P)

def low (t : Test) (r : Params) : Form :=
  let f := Form.data 11 t.F
  let p := Form.data 12 t.P
  let z := Form.data 7 t.Z
  let h := 12*f-Form.radial 11 t.F
  let l := r.c * .mono 1
  7*Form.power (p+l*h) 2 - 6*l*f*(2*p+l*h)+6*r.d*Form.mono 1*f*h -
    3*(21*f*z-(3*(Form.radial 11 t.F*z)-f*Form.radial 7 t.Z))

def center (t : Test) (r : Params) : Form :=
  let f := Form.data 11 t.F
  let h := 12*f-Form.radial 11 t.F
  (Form.data 25 t.N+2*r.c*Form.mono 26)*Form.data 12 t.P +
    Form.power r.c 2*Form.mono 27*h -
    (Form.mono 25*Form.data 7 t.Z + f*Form.data 26 t.W) - Form.mono 27*Form.data 5 t.Y

def verify (t : Test) (r : Params) (s : Corrections) (k : ℕ) : Bool :=
  Form.check 29 k 0 (Form.project 0 t.N-r.u) &&
  Form.check 29 k 0 (Form.project 25 t.N-r.a) &&
  Form.check 29 k 0 (t.first-r.modulus*Form.data 37 s.first) &&
  Form.check 29 k 8 (t.low r-r.modulus*Form.data 7 s.low) &&
  Form.check 29 k 33 (t.center r-r.modulus*Form.data 32 s.center)

variable {e : Point R} {t : Test} {r : Params} {s : Corrections} {u : R}

theorem run_lit (e : Point R) (n : ℕ) [n.AtLeastTwo] :
    Form.run e (ofNat(n) : Form) = (ofNat(n) : R[X]) := Form.run_ofNat e n

theorem first_run (e : Point R) (t : Test) :
    Form.run e t.first =
      -bracket 7 3 (rep e 11 t.F) (rep e 25 t.N) - 7*(X^25*rep e 12 t.P) := by
  simp only [first,run_lit,Form.run_sub,Form.run_mul,Form.run_data,
    Form.run_radial,Form.run_mono,bracket]
  push_cast
  ring

theorem low_run (t : Test) (hc : Form.run e r.c = C c) (hd : Form.run e r.d = C d) :
    Form.run e (t.low r) =
      obstruction (rep e 11 t.F) (rep e 12 t.P) (rep e 7 t.Z) c d := by
  simp only [low,run_lit,Form.run_sub,Form.run_add,Form.run_mul,Form.run_data,
    Form.run_radial,Form.run_mono,Form.run_power,hc,hd,obstruction,top,bracket]
  push_cast
  ring

theorem center_run (t : Test) (hc : Form.run e r.c = C c) :
    Form.run e (t.center r) = right (rep e 11 t.F) (rep e 12 t.P) (rep e 25 t.N) c -
      (X^25*rep e 7 t.Z + rep e 11 t.F*rep e 26 t.W) - X^27*rep e 5 t.Y := by
  simp only [center,run_lit,Form.run_sub,Form.run_add,Form.run_mul,Form.run_data,
    Form.run_radial,Form.run_mono,Form.run_power,hc,right,top]

theorem sound [CharP R 29] (h : t.verify r s k = true) (hz : e.z^k = 0)
    (hu : Form.run e r.u = C u) (ha : Form.run e r.a = C a)
    (hc : Form.run e r.c = C c) (hd : Form.run e r.d = C d) (hm : Form.run e r.modulus = 0) :
    Candidate (rep e 11 t.F) (rep e 12 t.P) (rep e 25 t.N) (rep e 7 t.Z)
      (rep e 26 t.W) (rep e 5 t.Y) u a c d := by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have hp : 0 < 29 := by decide
  have hq : 29 ≤ 64 := by decide
  have a₁ := Form.eq_zero hp hq hz h₁
  have a₂ := Form.eq_zero hp hq hz h₂
  have a₃ := Form.eq_zero hp hq hz h₃
  have a₄ := Form.low hp hq hz h₄
  have a₅ := Form.low hp hq hz h₅
  rw [Form.run_sub,Form.run_project _ _ (by decide : 0 ≤ 25),hu,sub_eq_zero] at a₁
  rw [Form.run_sub,Form.run_project _ _ (le_refl 25),ha,sub_eq_zero] at a₂
  rw [Form.run_sub,Form.run_mul,hm,zero_mul,sub_zero,first_run,sub_eq_zero] at a₃
  rw [Form.run_sub,Form.run_mul,hm,zero_mul,sub_zero,low_run _ hc hd] at a₄
  rw [Form.run_sub,Form.run_mul,hm,zero_mul,sub_zero,center_run _ hc] at a₅
  exact ⟨bound ..,bound ..,bound ..,C_injective a₁,C_injective a₂,a₃,
    by rwa [Agree,sub_zero],a₅⟩

end Test

end J2.ElevenFive
