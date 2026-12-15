module

public import J2.ElevenThird.Readout

/-! # A degree-forty remainder with an invertible leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial Check.Filtered GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


local notation "rep" => Check.Filtered.row

structure Evidence where
  face : Face
  aux : Code
  primitive : Code
  remainder : Code
  multiple : Code
  inverse : Check.Sum
  quotient : Check.Sum

namespace Evidence

def normal (r : Evidence) : Bool :=
  [0,1,20,49].all fun i => Form.check 29 1 0 (Form.project i r.primitive)

def division (r : Evidence) : Bool :=
  Form.check 29 1 0 (r.face.value r.aux + r.face.image r.primitive -
    (Form.data 40 r.remainder + modulus * Form.data 92 r.multiple))

def invertible (r : Evidence) : Bool :=
  Form.check 29 1 0 (Form.project 40 r.remainder*Form.input r.inverse -
    (unitForm.power 3 + modulus*Form.input r.quotient))

variable [CharP K 29] {e : Point K} {r : Evidence}

theorem normal_ok (hz : e.z^1 = 0) (h : r.normal = true) : Reduced (rep e 53 r.primitive) := by
  have hh (i : ℕ) (hi : i ∈ [0,1,20,49]) : (rep e 53 r.primitive).coeff i = 0 := by
    have ht : i ≤ 53 := by simp at hi; omega
    have he := Form.eq_zero (by decide : 0 < 29) (by decide) hz (List.all_eq_true.mp h i hi)
    rwa [Form.run_project _ _ ht,C_eq_zero] at he
  refine ⟨X_pow_dvd_iff.mpr ?_,bound ..,hh 20 (by decide),hh 49 (by decide)⟩
  intro i hi
  apply hh
  simp
  omega

theorem division_ok (hz : e.z^1 = 0) (hm : Form.run e modulus = 0)
    (hd : Form.run e shiftForm = C d) (ha : r.face.checkAux r.aux = true)
    (ht : r.division = true) :
    5*target (rep e 12 r.face.A) (rep e 12 r.face.P) (rep e 28 r.face.N)
      (rep e 28 r.face.H) 0 d + column (rep e 12 r.face.A) (rep e 53 r.primitive) =
      rep e 40 r.remainder := by
  have he := Form.eq_zero (by decide : 0 < 29) (by decide) hz ht
  rwa [Form.run_sub,sub_eq_zero,Form.run_add,Form.run_add,Face.value_run hz hd ha,
    Face.image_run,Form.run_mul,hm,zero_mul,add_zero,Form.run_data] at he

theorem invertible_ok (hz : e.z^1 = 0) (hm : Form.run e modulus = 0)
    (hu : Form.run e unitForm = C u) (hn : u ≠ 0) (ht : r.invertible = true) :
    (rep e 40 r.remainder).coeff 40 ≠ 0 := by
  have he := Form.eq_zero (by decide : 0 < 29) (by decide) hz ht
  rw [Form.run_sub,sub_eq_zero,Form.run_add,Form.run_mul,Form.run_mul,hm,zero_mul,
    add_zero,Form.run_power,hu,Form.run_project _ _ (by decide : 40 ≤ 40)] at he
  intro hh
  rw [hh,map_zero,zero_mul] at he
  exact pow_ne_zero 3 (C_ne_zero.mpr hn) he.symm

end Evidence

theorem reject [CharP K 29] {t : K} {s : Corrections} {l : Test} {r : Evidence}
    (h : System f p N Z H c d) (he : Necessary f p N H c d)
    (hn : N.coeff 0 ≠ 0) (hc : c = 0) (ht : t = 0 ∨ t^2+20*t+25 = 0)
    (hf : f = family 7 3 t)
    (ha : N.coeff 25 = (25+24*t+8*t^2+t^3)*N.coeff 0)
    (hd : d = (9+7*t+21*t^2+21*t^3)*N.coeff 0^2)
    (h₁ : Form.check 29 1 0 (Form.data 11 l.F-Ordinary.shape 7 3) = true)
    (h₂ : l.verify params s 1 = true) (h₃ : matchRows l r.face = true)
    (h₄ : r.face.checkAux r.aux = true) (h₅ : r.normal = true)
    (h₆ : r.division = true) (h₇ : r.invertible = true) : False := by
  let e := point t (N.coeff 0)
  have hz : e.z^1 = 0 := zero_pow (by decide)
  have hm : Form.run e modulus = 0 := modulus_zero ht _
  have hs : Form.run e shiftForm = C d := by rw [hd]; exact shift_run ..
  obtain ⟨hF,hP,hN,hH⟩ := rebuild h ht hf ha hc hd h₁ h₂
  rw [hN,hF,hP,hH,hc] at he
  obtain ⟨hA,B,hB,hh⟩ := face_necessary hz h₃ he
  have hr := Evidence.division_ok hz hm hs h₄ h₆
  apply hh.impossible hA hB (Evidence.normal_ok hz h₅)
  · rw [hr]
    exact bound ..
  · rw [hr]
    exact Evidence.invertible_ok hz hm (unit_run ..) hn h₇

end J2.ElevenThird
