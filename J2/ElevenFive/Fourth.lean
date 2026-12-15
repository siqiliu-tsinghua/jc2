module

public import J2.ElevenFive.Classify
public import J2.Good.Newton
public import J2.GD.Jet.Agree
public import J2.Check.Lanes.Form

/-! # The fourth coefficient of the cubic root in the three reduced families -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial

variable {K : Type*} [Field K] {a b t J : K} {f g l : Polynomial K} {m n i j : ℕ}

local notation "L" => Good.linear
local notation "Φ" => frobenius K 29

open Check.Lanes

def coeffForm (m n i : ℕ) : Form :=
  Form.total (fun j => .int ((m.choose (i-j) * n.choose j : ℕ):ℤ) * Form.power .fst j) (i+1)

def horner : List ℤ → Form
  | [] => 0
  | h::l => .int h + Form.fst * horner l

theorem coeffForm_eval (e : Form.Env K) (m n i : ℕ) :
    Form.eval e (coeffForm m n i) = (family m n e.x).coeff i := by
  rw [coeffForm,Form.eval_total,family,mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (L e.x^n).coeff j*(L 1^m).coeff k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_linear,coeff_linear,Form.eval_mul,Form.eval_int,Form.eval_power,Form.eval_fst,
    Int.cast_natCast,Nat.cast_mul,one_pow]
  ring

variable [CharP K 29]

theorem pow29 (h : f.coeff 0 = 1) : GD.Agree 29 (f^29) 1 := by
  have he : X ∣ f-1 := X_dvd_iff.mpr (by rw [coeff_sub,h,coeff_one_zero,sub_self])
  have ht := pow_dvd_pow_of_dvd he 29
  rw [sub_pow_expChar,one_pow] at ht
  exact ht

theorem mod29 (h : f.coeff 0 = 1) (i : ℕ) : GD.Agree 29 (f^i) (f^(i%29)) := by
  have he := (GD.Agree.refl (f^(i%29))).mul ((pow29 h).pow (i/29))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at he
  exact he

theorem root_family (hm : i*3%29 = m) (hn : j*3%29 = n) :
    GD.Jet 1 3 5 (family m n t) (family i j t) := by
  refine ⟨by decide,by simp [family,Good.linear],by simp [family,Good.linear],?_⟩
  rw [pow_one,family,family,mul_pow,← pow_mul,← pow_mul,← hm,← hn]
  have hh := (mod29 (Good.linear_zero (1:K)) (i*3)).mul (mod29 (Good.linear_zero t) (j*3))
  exact (pow_dvd_pow X (by decide : 5 ≤ 29)).trans hh

theorem nonzero_four (u : List ℤ) (r : ℤ) (v : ℕ)
    (h : (family m n t).coeff 29 = (v:K)*t^29)
    (he : Form.test 29 (.int r * (coeffForm m n 29 - .int v * Form.power .fst 29)
        + horner u * coeffForm i j 4 - 1) = true) :
    (family i j t).coeff 4 ≠ 0 := by
  intro hz
  have hh := Form.verified ⟨t,0,fun _ => 0⟩ (by decide : 0 < 29) (by decide) he
  simp only [Form.eval_sub,Form.eval_add,Form.eval_mul,Form.eval_power,Form.eval_fst,
    Form.eval_int,Int.cast_natCast,coeffForm_eval,h,hz,sub_self,mul_zero,add_zero,
    zero_sub,neg_eq_zero] at hh
  change ((1:ℤ):K) = 0 at hh
  norm_num at hh

set_option maxHeartbeats 1000000 in
theorem Mark.fourth (h : Mark f t) :
    ∃ g, GD.Jet 1 3 5 f g ∧ g.coeff 4 ≠ 0 := by
  cases h with
  | positive t hh =>
    refine ⟨family 12 1 t,root_family (by decide) (by decide),?_⟩
    exact nonzero_four (m := 20) (n := 21)
      [15,3,18,21,10,2,12,14,26,20,17,8,13,28,2,2,19,28,19,26,3,26,11,8,19,27,17,15,3]
      22 1 (by simpa using hh) (by decide +kernel)
  | negative t hh =>
    refine ⟨family 20 1 t,root_family (by decide) (by decide),?_⟩
    exact nonzero_four (m := 14) (n := 21)
      [15,5,21,7,12,4,11,23,27,9,3,1,10,13,14,18,18,17,9,22,15,9,3,1,10,13,14,24,8]
      14 1 (by simpa using hh) (by decide +kernel)
  | mixed t _ _ hh =>
    refine ⟨family 12 20 t,root_family (by decide) (by decide),?_⟩
    exact nonzero_four (m := 20) (n := 14)
      [15,2,5,10,3,28,13,2,10,8,20] 1 0 (by simpa using hh) (by decide +kernel)

end J2.ElevenFive
