module

public import J2.MixedOrbit.Angles
public import J2.MixedOrbit.Transfer

/-! # Both base diagonals are regular for every reduced parameter -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense
namespace Data

variable {K : Type*} [Field K] {x y z a b w : K} {E : Term.Env K}

open OuterFour.Encoded

def outer (x : K) : Fixed K :=
  ⟨val x outerRate,val x outerAccel,val x outerThird,val x outerRatio⟩

def inner (x : K) : Fixed K :=
  ⟨val x innerRate,val x innerAccel,val x innerThird,val x innerRatio⟩

def baseChecks (S : ℕ → Term) (R A C I : ℕ) : List Term :=
  [S 0*Term.lit I-1,S 1-Term.lit R*144*S 0,
   2*S 2-(Term.lit R*159*S 1+Term.lit A*126*S 0),
   3*S 3-(Term.lit R*174*S 2+Term.lit A*141*S 1+Term.lit C*108*S 0)]

def angles :=
  baseChecks (zero profile) outerRate outerAccel outerThird outerUnit ++
  baseChecks (innerTop profile) innerRate innerAccel innerThird innerUnit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem baseCertificate : angles.all (fun g => g.test rules) = true := by decide +kernel

theorem read_base {S : ℕ → Term} {T : ℕ → K} {R A C I : ℕ}
    (hv : ∀ i, Term.eval E (S i) = T i) (h : Term.Holds E (baseChecks S R A C I)) :
    T 0 ≠ 0 ∧ Base T (val E.x R) (val E.x A) (val E.x C) := by
  simp only [baseChecks,Term.holds_cons,Term.holds_nil,Term.eval_mul,Term.eval_sub,
    Term.eval_add,Term.eval_lit,hv,sub_eq_zero,and_true] at h
  repeat' rw [Term.eval_ofNat] at h
  norm_num at h
  exact ⟨left_ne_zero_of_mul (h.1.trans_ne one_ne_zero),h.2.1,h.2.2.1,h.2.2.2⟩

theorem regular [CharP K 61] (hx : val x modulus = 0) :
    Regular (val x mu) 1 (outer x) ∧ Regular (val x mu) 0 (inner x) := by
  let E : Term.Env K := ⟨x,fun _ => 0⟩
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have h := Term.Holds.cert (e := E) (valid hx) baseCertificate
  rw [angles,Term.holds_append] at h
  have hp := profile_view E
  have h₀ := read_base (top_eq hp (degree _).le) h.1
  have h₁ := read_base (inner_top hp) h.2
  obtain ⟨_,_,ho,hi,_⟩ := simple hx
  rw [shape_eq] at ho hi
  exact ⟨⟨h₀.1,h₀.2,ho⟩,h₁.1,h₁.2,hi⟩

end Data

end J2.MixedOrbit
