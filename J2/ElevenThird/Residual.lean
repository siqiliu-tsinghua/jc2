module

public import J2.ElevenThird.Mirror

/-! # The residual system over both exceptional positive factors at once -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Check.Filtered GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


local notation "rep" => Check.Filtered.row

def point (t u : K) : Point K := ⟨0,fun x => if x = 2 then t else u⟩

def mark : Form := .param (0,2)
def unitForm : Form := .param (0,3)
def modulus := mark*(mark.power 2+20*mark+25)
def ordinate := (25+24*mark+8*mark.power 2+mark.power 3)*unitForm
def shiftForm := (9+7*mark+21*mark.power 2+21*mark.power 3)*unitForm.power 2
def params : Params := ⟨unitForm,ordinate,0,shiftForm,modulus⟩

variable {t : K} {l : Test} {s : Corrections}

theorem mark_run (t u : K) : Form.run (point t u) mark = C t :=
  Ordinary.prime _ (by decide : Nat.Prime 2)

theorem unit_run (t u : K) : Form.run (point t u) unitForm = C u :=
  Ordinary.prime _ (by decide : Nat.Prime 3)

theorem modulus_zero (ht : t = 0 ∨ t^2+20*t+25 = 0) (u : K) :
    Form.run (point t u) modulus = 0 := by
  have hh := mul_eq_zero.mpr ht
  simpa only [modulus,Form.run_mul,Form.run_add,Form.run_power,Test.run_lit,mark_run,
    map_mul,map_add,map_pow,map_ofNat,map_zero] using congrArg C hh

theorem ordinate_run (t u : K) : Form.run (point t u) ordinate =
    C ((25+24*t+8*t^2+t^3)*u) := by
  simp only [ordinate,Form.run_mul,Form.run_add,Form.run_power,Test.run_lit,mark_run,
    unit_run,map_mul,map_add,map_pow,map_ofNat]

theorem shift_run (t u : K) : Form.run (point t u) shiftForm =
    C ((9+7*t+21*t^2+21*t^3)*u^2) := by
  simp only [shiftForm,Form.run_mul,Form.run_add,Form.run_power,Test.run_lit,mark_run,
    unit_run,map_mul,map_add,map_pow,map_ofNat]

theorem rebuild [CharP K 29] (h : System f p N Z H c d)
    (ht : t = 0 ∨ t^2+20*t+25 = 0) (hf : f = family 7 3 t)
    (ha : N.coeff 25 = (25+24*t+8*t^2+t^3)*N.coeff 0) (hc : c = 0)
    (hd : d = (9+7*t+21*t^2+21*t^3)*N.coeff 0^2)
    (h₁ : Form.check 29 1 0 (Form.data 11 l.F-Ordinary.shape 7 3) = true)
    (h₂ : l.verify params s 1 = true) :
    let e := point t (N.coeff 0)
    f = rep e 11 l.F ∧ p = rep e 12 l.P ∧ N = rep e 25 l.N ∧ H = rep e 26 l.W := by
  let e := point t (N.coeff 0)
  have hz : e.z^1 = 0 := zero_pow (by decide)
  have hr : rep e 11 l.F = f := (Ordinary.shape_ok hz h₁).trans hf.symm
  have h₀ : Form.run e params.c = C c := by
    rw [hc,map_zero,params,Form.run_ofNat,Nat.cast_zero]
  have h₃ : Form.run e params.a = C (N.coeff 25) := by rw [ha]; exact ordinate_run ..
  have h₄ : Form.run e params.d = C d := by rw [hd]; exact shift_run ..
  have he := Test.sound h₂ hz (unit_run ..) h₃ h₀ h₄ (modulus_zero ht _)
  rw [hr] at he
  obtain ⟨hn,hp,_,hw,_⟩ := h.compare he
  exact ⟨hr.symm,hp,hn,hw⟩

end J2.ElevenThird
