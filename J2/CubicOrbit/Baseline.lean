module

public import J2.CubicOrbit.Constants
public import J2.OuterFour.Encoded

/-! # Recovering the base variation constants and their unit denominators -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

open J2.Dense OuterFour.Encoded
namespace Data

variable {K : Type*} [Field K] {x : K} {E : Term.Env K}

def cubic (x : K) : K[X] := C (val x last)+C (val x middle)*X+C x*X^2+X^3
def main (x : K) : K[X] := (X-1)^4*cubic x

def seed : Sequence
  | 0 => .lit last
  | 1 => .lit middle
  | 2 => .lit 64
  | 3 => 1
  | _ => 0

def profile := (Sequence.away 4).prod seed
def sample := zero profile

def baseChecks : List Term :=
  let r := Term.lit rate
  let a := Term.lit accel
  let c := Term.lit third
  [sample 0*Term.lit invTop-1,Term.lit last*Term.lit invLast-1,
   sample 1-r*144*sample 0,2*sample 2-(r*159*sample 1+a*126*sample 0),
   3*sample 3-(r*174*sample 2+a*141*sample 1+c*108*sample 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem checked : baseChecks.all (fun g => g.test rules) = true := by
  decide +kernel

theorem cubic_degree (x : K) : (cubic x).natDegree ≤ 3 := by
  unfold cubic
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      exact (natDegree_C_mul_le ..).trans (by simp)
    exact (natDegree_C_mul_le ..).trans (by simp)
  simp

theorem degree (x : K) : (main x).natDegree ≤ 7 :=
  natDegree_mul_le.trans (Nat.add_le_add (show ((X-1:K[X])^4).natDegree ≤ 4 by
    rw [← map_one (C : K →+* K[X]),natDegree_pow,natDegree_X_sub_C])
    (cubic_degree x))

theorem seed_view (E : Term.Env K) : View E seed (cubic E.x) := by
  intro i
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [seed,Term.eval_lit,cubic,coeff_add,coeff_C_mul,coeff_X_pow,
      coeff_C,coeff_X]
    all_goals norm_num
    all_goals first | exact (Term.eval_lit E 64).symm.trans (Term.eval_param E)
                    | rw [Term.eval_ofNat,Nat.cast_one]
  | i+4 =>
    rw [coeff_eq_zero_of_natDegree_lt ((cubic_degree E.x).trans_lt (by omega)),seed,
      Term.eval_ofNat,Nat.cast_zero] <;> omega

theorem profile_view (E : Term.Env K) : View E profile (main E.x) :=
  (View.away E 4).prod (seed_view E)

theorem sample_eq (E : Term.Env K) (i : ℕ) :
    Term.eval E (sample i) = top 1 (main E.x) i :=
  top_eq (profile_view E) (degree E.x) i

theorem valid (hx : val x modulus = 0) : rules.Valid x := by
  refine ⟨by decide,by decide,?_⟩
  simp only [rules]
  have h := encode_ok x modulus
  rw [hx] at h
  exact h

variable [CharP K 61]

theorem baseline (hx : val x modulus = 0) :
    top 1 (main x) 0 ≠ 0 ∧ val x last ≠ 0 ∧
    Base (top 1 (main x)) (val x rate) (val x accel) (val x third) := by
  let E : Term.Env K := ⟨x,fun _ => 0⟩
  let : CharP K rules.prime := inferInstanceAs (CharP K 61)
  have h := Term.Holds.cert (e := E) (valid hx) checked
  simp only [baseChecks,Term.holds_cons,Term.holds_nil,Term.eval_mul,Term.eval_sub,
    Term.eval_add,Term.eval_lit,sample_eq,sub_eq_zero,and_true] at h
  repeat' rw [Term.eval_ofNat] at h
  norm_num at h
  obtain ⟨h₀,h₁,hr,ha,hc⟩ := h
  refine ⟨?_,?_,hr,ha,hc⟩
  · exact left_ne_zero_of_mul (h₀.trans_ne one_ne_zero)
  exact left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)

end Data

end J2.CubicOrbit
