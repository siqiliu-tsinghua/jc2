module

public import J2.Octuple380.Tables

/-! # Combining the degree-five identity and the three minors -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Check.Lanes
local notation "δ" => GD.radial

namespace Test
variable {e : Form.Env K}

def zeroes (e : Form.Env K) (fs : List Form) := ∀ f ∈ fs, Form.eval e f = 0

def obstructions (t : Tables) : List Form :=
  let x := t.F 1
  let y := t.F 2
  let z := t.F 3
  let b := t.U 19
  let m := difference (times 9 (conv t.U t.U)) (conv t.U t.H)
  let p := b*b-m 38
  let q := -m 39
  let r := -m 40
  let e := -t.H 20
  let l := -t.H 21-x*t.H 20
  let r₁ := b*b+17*p
  let r₂ := x*(b*b+15*p)+18*q-4*b*e
  let r₃ := 3*(y*(b*b+13*p)+16*x*q+19*r-4*b*l)+7*(e*e)
  [x*r₂-2*y*r₁,x*r₃-9*z*r₁,2*y*r₃-9*z*r₂]

def eqn (p : Chart) (t : Tables) (i : ℕ) :=
  (p.euler (i+3)).power 7-3*(p.short 3).power 7*conv t.F t.F (i*7)

def equations (p : Chart) (t : Tables) :=
  p.short 2 :: eqn p t 1 :: eqn p t 2 :: obstructions t

def combine : List Form → List (List ℕ) → Form
  | [],_ | _,[] => 0
  | _::fs,[]::cs => combine fs cs
  | f::fs,c::cs => f*cell c+combine fs cs

def check (p : Chart) (t : Tables) (k : ℕ) (cs : List (List ℕ)) : Bool :=
  (combine (equations p t) cs-(p.short 3).power k).test 7

variable {p : Chart} {t : Tables}

theorem combinations {fs : List Form} (hz : zeroes e fs) (cs : List (List ℕ)) :
    Form.eval e (combine fs cs) = 0 := by
  induction fs generalizing cs with
  | nil => rw [combine,Form.eval_ofNat,Nat.cast_zero]
  | cons f fs ih =>
    cases cs with
    | nil => rw [combine,Form.eval_ofNat,Nat.cast_zero]; simp
    | cons c cs =>
      have hf := hz f List.mem_cons_self
      have he := ih (fun g hg => hz _ (List.mem_cons_of_mem _ hg)) cs
      cases c with
      | nil => exact he
      | cons => rw [combine,Form.eval_add,Form.eval_mul,hf,zero_mul,zero_add,he]; simp

theorem minors_vanish (hf : Reads e t.F f) (hu : Reads e t.U U) (hh : Reads e t.H H)
    (h : Compatible f U H) : zeroes e (obstructions t) := by
  have ht : Reads e (difference (times 9 (conv t.U t.U)) (conv t.U t.H)) (tail U H) := by
    rw [tail,sq]
    exact ((hu.conv hu).times 9).difference (hu.conv hh)
  have hv := h.vanish
  simp only [minors,rowOne,rowTwo,rowThree,sq] at hv
  unfold Reads at hf hu hh ht
  simp only [zeroes,obstructions,List.forall_mem_cons,Form.eval_sub,Form.eval_add,
    Form.eval_neg,Form.eval_mul,hf,hu,hh,ht,sub_eq_zero]
  repeat rw [Form.eval_ofNat]
  exact ⟨hv.1,hv.2.1,hv.2.2,by simp⟩

variable [CharP K 7]

theorem sound (h : p.fits e A B E D) (s : Feasible A B E D) (ht : t.test p = true) :
    zeroes e (equations p t) := by
  obtain ⟨hf,U,H,hu,hh,hc⟩ := Tables.valid h s ht
  have hs := h.short s
  have he : Form.eval e (p.short 3) = gap A B E D := by rw [hs,coeff_sub,gap]
  have hr (i : ℕ) : Form.eval e (eqn p t i) = 0 := by
    rw [eqn,Form.eval_sub,Form.eval_mul,Form.eval_mul,
      Form.eval_power,h.euler s,Form.eval_ofNat,Form.eval_power,he,hf.conv hf,
      sub_eq_zero,← sq]
    exact s.rule i
  simp only [equations,zeroes,List.forall_mem_cons]
  exact ⟨by rw [hs,coeff_sub,s.matching.coeff (by decide : 2 < 3),sub_self],hr 1,hr 2,
    minors_vanish hf hu hh hc⟩

theorem refute (h : p.fits e A B E D) (s : Feasible A B E D) (ht : t.test p = true)
    {k : ℕ} {cs : List (List ℕ)} (hc : check p t k cs = true) : False := by
  have he := same e hc
  rw [combinations (sound h s ht),Form.eval_power,h.short s,coeff_sub] at he
  exact pow_ne_zero k s.distinct he.symm

end Test

end J2.Octuple380
