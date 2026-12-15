module

public import J2.MixedOrbit.Constants
public import J2.MixedOrbit.Ninth
public import J2.OuterFour.Ratio

/-! # The parameter is separable and recovers solutions to all three equations -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense
namespace Data

variable {K : Type*} [Field K] {x y z a b w : K} {E : Term.Env K}

def shape : List ℤ := [48,-120,435,-440,750]

theorem shape_eq (z : K) : Check.Horner.val z shape = quartic z := by
  norm_num [Check.Horner.val,shape,quartic]
  ring

def horner (t : Term) : List ℤ → Term
  | [] => 0
  | i::l => Term.int i+t*horner t l

theorem eval_horner (E : Term.Env K) (t : Term) (l : List ℤ) :
    Term.eval E (horner t l) = Check.Horner.val (Term.eval E t) l := by
  induction l with
  | nil => rw [horner,Term.eval_ofNat,Nat.cast_zero,Check.Horner.val]
  | cons i l ih =>
    rw [horner,Term.eval_add,Term.eval_mul,Term.eval_int,ih,Check.Horner.val]

def checks : List Term :=
  [(jet 255 modulus).2*Term.lit inverseSlope-1,
   horner (.lit mu) ninth,horner (.lit outerRatio) shape,horner (.lit innerRatio) shape,
   Term.lit mu+Term.lit outerRatio+2*Term.lit innerRatio-Term.lit 64]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem checked : checks.all (fun g => g.test rules) = true := by
  decide +kernel

theorem valid (h : val x modulus = 0) : rules.Valid x := by
  refine ⟨by decide,by decide,?_⟩
  simp only [rules]
  have he := encode_ok x modulus
  rw [h] at he
  exact he

variable [CharP K 61]

theorem simple (hx : val x modulus = 0) :
    (derivative (poly K 255 modulus)).eval x ≠ 0 ∧
    Check.Horner.val (val x mu) ninth = 0 ∧
    Check.Horner.val (val x outerRatio) shape = 0 ∧
    Check.Horner.val (val x innerRatio) shape = 0 ∧
    val x mu+val x outerRatio+2*val x innerRatio = x := by
  let E : Term.Env K := ⟨x,fun _ => 0⟩
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have h := Term.Holds.cert (e := E) (valid hx) checked
  simp only [checks,Term.holds_cons,Term.holds_nil,Term.eval_mul,Term.eval_sub,
    Term.eval_add,eval_horner,(eval_jet E 255 modulus).2,sub_eq_zero,and_true] at h
  rw [Term.eval_param] at h
  simp only [Term.eval_lit] at h
  repeat' rw [Term.eval_ofNat] at h
  norm_num at h
  exact ⟨left_ne_zero_of_mul (h.1.trans_ne one_ne_zero),h.2⟩

end Data

end J2.MixedOrbit
