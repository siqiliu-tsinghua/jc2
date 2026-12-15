module

public import J2.ElevenAdic.Family

/-! # A certified change of rows for the initial constraints -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

open Check.Filtered

/-- A row operation on six residuals together with its initial form and tail. -/
structure Line where
  depth : ℕ
  combo : List (ℕ × Key × ℕ)
  front : Check.Sum
  tail : Code

namespace Line

local notation "rep" => Check.Filtered.row

def combine (y : Code) : List (ℕ × Key × ℕ) → Form
  | [] => 0
  | (i,k,a)::s => Form.param k * Form.num a * Form.project (min i 5) y + combine y s

def check (d : ℕ) (y : Code) (l : Line) : Bool :=
  l.depth < d && Form.check 29 d 0 (combine y l.combo -
    (Form.param (l.depth,1)*Form.input l.front +
      Form.param (l.depth+1,1)*Form.data 0 l.tail))

theorem combine_run {R : Type*} [CommRing R] {e : Point R} {y : Code}
    (hz : rep e 5 y = 0) (s : List (ℕ × Key × ℕ)) :
    Form.run e (combine y s) = 0 := by
  induction s with
  | nil => rw [combine,Form.run_ofNat,Nat.cast_zero]
  | cons t s ih =>
    obtain ⟨i,k,a⟩ := t
    rw [combine,Form.run_add,Form.run_mul,Form.run_project e _ (min_le_right i 5),
      hz,coeff_zero,map_zero,mul_zero,ih,add_zero]

theorem sound (h : Zoom O j k) {y : Code} {l : Line} (hz : rep h.point 5 y = 0)
    (hh : check (cutoff j) y l = true) : Check.eval h.env l.front = 0 := by
  have := h.char
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hd,ht⟩ := hh
  have he := Form.eq_zero (by decide : 0 < 29) (by decide) h.nilpotent ht
  rw [Form.run_sub,combine_run hz,sub_eq_zero,Form.run_add,Form.run_mul,
    Form.run_mul,Form.run_param,Form.run_param,Form.run_data,Form.run_input] at he
  have hx := congrArg (fun p => coeff p 0) he.symm
  simp only [coeff_add,coeff_C_mul,coeff_C_zero,coeff_zero,Check.Filtered.factor,Check.value_one,
    mul_one] at hx
  exact h.read hd l.front _ hx

end Line

theorem Zoom.initial (h : Zoom O j k) {t : Test} {l : List Line}
    (hf : matchFamily j t = true) (ht : t.verify (params j) empty (cutoff j) = true)
    (hl : l.all (Line.check (cutoff j) t.Y) = true) :
    Check.Zeroes h.env (l.map Line.front) := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact Line.sound h (h.residual hf ht) (List.all_eq_true.mp hl r hr)

end J2.ElevenAdic
