module

public import J2.ElevenFive.Test
public import J2.ElevenFive.Classify
public import J2.Check.Lanes.Power

/-! # Reading the six constraints in each ordinary parameter algebra -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Check.Filtered

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


namespace Ordinary

local notation "rep" => Check.Filtered.row

def params (h : Check.Sum) : Params :=
  ⟨.param (0,3),.param (0,5),.param (0,7),.param (0,11),.input h⟩

def env (t u a c d : K) : ℕ → K :=
  fun m => if m = 2 then t else if m = 3 then u else if m = 5 then a
    else if m = 7 then c else if m = 11 then d else 0

def shape (m n : ℕ) : Form :=
  Form.power (1 + Form.mono 1) m * Form.power (1 + Form.param (0,2)*Form.mono 1) n

def projections (y : Code) : ℕ → List Check.Sum → Bool
  | _, [] => true
  | i, r::rs => i ≤ 5 && Form.check 29 1 0 (Form.project i y-Form.input r) &&
      projections y (i+1) rs

theorem prime (e : Point K) {i : ℕ} (hi : Nat.Prime i) :
    Form.run e (.param (0,i)) = C (e.vars i) := by
  rw [Form.run_param]
  simp [Check.Filtered.factor,Check.value_prime _ hi]

variable [CharP K 29] {e : Point K} {W : K[X]} {t : K} {r₀ : Check.Sum}
    {y : Code} {rs : List Check.Sum} {l₀ : Test} {s : Corrections}

theorem projections_ok (hz : e.z^1 = 0) (h : projections y i rs = true)
    (he : rep e 5 y = 0) : Check.Zeroes e.vars rs := by
  induction rs generalizing i with
  | nil => intro f hf; contradiction
  | cons r l ih =>
    simp only [projections,Bool.and_eq_true,decide_eq_true_eq] at h
    have hr := Form.eq_zero (by decide : 0 < 29) (by decide) hz h.1.2
    rw [Form.run_sub,Form.run_project _ _ h.1.1,Form.run_input,sub_eq_zero,he,coeff_zero] at hr
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact C_injective hr.symm
    · exact ih h.2 _ hf

theorem shape_ok (hz : e.z^1 = 0)
    (h : Form.check 29 1 0 (Form.data 11 l₀.F - shape m n) = true) :
    rep e 11 l₀.F = family m n (e.vars 2) := by
  have hh := Form.eq_zero (by decide : 0 < 29) (by decide) hz h
  rw [Form.run_sub,Form.run_data,sub_eq_zero,shape,Form.run_mul,Form.run_power,Form.run_power,
    Form.run_add,Form.run_add,Form.run_ofNat,Nat.cast_one,Form.run_mono,Form.run_mul,
    prime e (by decide),pow_one] at hh
  simpa [family,Good.linear] using hh

theorem test (h : System (family m n t) p N Z W c d)
    (he : Check.eval (env t (N.coeff 0) (N.coeff 25) c d) r₀ = 0)
    (hf : Form.check 29 1 0 (Form.data 11 l₀.F - shape m n) = true)
    (ht : l₀.verify (params r₀) s 1 = true) (hr : projections l₀.Y 0 rs = true) :
    Check.Zeroes (env t (N.coeff 0) (N.coeff 25) c d) rs := by
  let e : Point K := ⟨0,env t (N.coeff 0) (N.coeff 25) c d⟩
  have hz : e.z^1 = 0 := zero_pow (by decide)
  have hm : Form.run e (params r₀).modulus = 0 := by
    rw [params,Form.run_input,show e.vars = _ from rfl,he,map_zero]
  have hh := Test.sound (u := N.coeff 0) (a := N.coeff 25) (c := c) (d := d)
    ht hz (prime e (i := 3) (by decide)) (prime e (i := 5) (by decide))
    (prime e (i := 7) (by decide)) (prime e (i := 11) (by decide)) hm
  have h₁ : rep e 11 l₀.F = family m n t := shape_ok hz hf
  rw [h₁] at hh
  exact projections_ok hz hr (h.compare hh).2.2.2.2

end Ordinary

end J2.ElevenFive
