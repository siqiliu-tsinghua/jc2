module

public import J2.ElevenAdic.Truncate
public import J2.ElevenFive.Test

/-! # Polynomial inputs for the filtered comparison at each of the three marks -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

open Check.Filtered

def params (j : ℕ) : Params where
  u := 1
  a := .param (amplitude j,Check.label 31) +
    Form.num (coupling j)* .param (wt j j (j+1),Check.label (j+1))
  c := .param (shear j,Check.label 32)
  d := .param (2*amplitude j,Check.label 33)
  modulus := 0

def translate (i : ℕ) : Form := Form.power (1+Form.mono 1) i
def adapted (j i : ℕ) : Form :=
  translate i - translate j - (Form.num i - Form.num j)*(translate j - translate (j-1))

def expansion (j : ℕ) : ℕ → Form
  | 0 => translate j
  | i+1 => expansion j i + Form.param (wt j j i,Check.label i)*adapted j i

def empty : Corrections := ⟨[],[],[]⟩

def matchFamily (j : ℕ) (t : Test) : Bool :=
  Form.check 29 (cutoff j) 0 (Form.data 11 t.F - expansion j 12)

theorem run_translate {R : Type*} [CommRing R] (e : Point R) (i : ℕ) :
    Form.run e (translate i) = (1+X)^i := by
  rw [translate,Form.run_power,Form.run_add,Form.run_ofNat,Form.run_mono,Nat.cast_one,pow_one]

theorem run_adapted {R : Type*} [CommRing R] (e : Point R) (j i : ℕ) :
    Form.run e (adapted j i) = (basis R j i) := by simp [adapted,basis,run_translate]

namespace Zoom

variable (h : Zoom O j k)

theorem factor_label (n : ℕ) (hi : i < 512) :
    factor h.point (n,Check.label i) = h.φ (h.ρ^n*h.raw i) := by
  rw [← h.slot hi,map_mul,map_pow,push_value]
  rfl

theorem coordinate (hi : i < 12) :
    factor h.point (wt j j i,Check.label i) = h.φ ((shift h.s.f).coeff i) := by
  rw [h.factor_label _ (by omega),h.first,raw,ite_eq_left hi]

theorem expansion_run (hn : n ≤ 12) :
    Form.run h.point (expansion j n) = ((1+X)^j +
      ∑ i ∈ Finset.range n, C ((shift h.s.f).coeff i)*basis O j i).map h.φ := by
  induction n with
  | zero => simp [expansion,run_translate]
  | succ n ih =>
    rw [expansion,Form.run_add,ih (by omega),Form.run_mul,Form.run_param,
      h.coordinate (by omega),run_adapted,Finset.sum_range_succ,← add_assoc]
    simp [basis]

theorem run_a : Form.run h.point (params j).a =
    C ((h.s.N.map h.φ).coeff 25) := by
  have ht : j+1 < 12 := by have hi := h.s.index; cases hi <;> decide
  simp only [params,Form.run_add,Form.run_mul,Form.run_num,Form.run_param,
    h.coordinate ht,h.factor_label _ (by decide : 31 < 512),coeff_map,h.last,
    map_add,map_mul,map_natCast]
  simp [raw]

theorem residual {t : Test} (hf : matchFamily j t = true)
    (ht : t.verify (params j) empty (cutoff j) = true) :
    Check.Filtered.row h.point 5 t.Y = 0 := by
  have := h.char
  have he := Form.eq_zero (by decide : 0 < 29) (by decide) h.nilpotent hf
  rw [Form.run_sub,Form.run_data,h.expansion_run le_rfl,
    ← expand_shift h.s,sub_eq_zero] at he
  have hu : Form.run h.point (params j).u = C ((h.s.N.map h.φ).coeff 0) := by
    change Form.run h.point 1 = _
    rw [Form.run_ofNat,Nat.cast_one,coeff_map,h.s.n₀,map_one,map_one]
  have hc : Form.run h.point (params j).c = C (h.φ h.s.c) := by
    simp only [params,Form.run_param,h.factor_label _ (by decide : 32 < 512),h.linear]
    simp [raw]
  have hd : Form.run h.point (params j).d = C (h.φ h.s.d) := by
    simp only [params,Form.run_param,h.factor_label _ (by decide : 33 < 512),h.square]
    simp [raw]
  have hr := Test.sound ht h.nilpotent hu h.run_a hc hd
    (show Form.run h.point 0 = 0 by rw [Form.run_ofNat,Nat.cast_zero])
  rw [he] at hr
  exact ((h.s.system.map h.φ).compare hr).2.2.2.2

end Zoom

end J2.ElevenAdic
