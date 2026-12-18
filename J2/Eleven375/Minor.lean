module

public import J2.ElevenFive.Cubic
public import J2.GD.TerminalValue

/-! # Nonvanishing of the cubic-root minor on the three reductions at 29 -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Polynomial Residue Poles
open scoped Classical

open ElevenFive Check.Lanes

variable {K : Type*} [Field K] {t : K} {f : K[X]} {m n i j : ℕ}

def minor (p : K[X]) : K := p.coeff 5*p.coeff 7-p.coeff 6*p.coeff 6

def witness (i j : ℕ) : Form :=
  coeffForm i j 5 * coeffForm i j 7 - coeffForm i j 6 * coeffForm i j 6

variable [CharP K 29]

theorem root (hm : i*3%29 = m) (hn : j*3%29 = n) :
    GD.Jet 1 3 8 (family m n t) (family i j t) := by
  refine ⟨by decide,by simp [family,Good.linear],by simp [family,Good.linear],?_⟩
  rw [pow_one,family,family,mul_pow,← pow_mul,← pow_mul,← hm,← hn]
  have hh := (mod29 (Good.linear_zero (1:K)) (i*3)).mul (mod29 (Good.linear_zero t) (j*3))
  exact (pow_dvd_pow X (by decide : 8 ≤ 29)).trans hh

theorem numerical (u r H G : List ℤ) (v : ℕ)
    (h : (family m n t).coeff 29 = (v:K)*t^29)
    (hH : Form.test 29 (horner H - (coeffForm m n 29 - .int v * Form.power .fst 29)) = true)
    (hG : Form.test 29 (horner G - witness i j) = true)
    (he : Form.test 29 (horner r * horner H + horner u * horner G - 1) = true) :
    minor (family i j t) ≠ 0 := by
  intro hz
  unfold minor at hz
  let e : Form.Env K := ⟨t,0,fun _ => 0⟩
  have h₁ := Form.verified e (by decide : 0 < 29) (by decide) hH
  have h₂ := Form.verified e (by decide : 0 < 29) (by decide) hG
  have hh := Form.verified e (by decide : 0 < 29) (by decide) he
  have hx : e.x = t := rfl
  simp only [Form.eval_sub,Form.eval_mul,Form.eval_power,Form.eval_fst,
    Form.eval_int,Int.cast_natCast,coeffForm_eval,hx,h,sub_self,sub_zero] at h₁
  simp only [witness,Form.eval_sub,Form.eval_mul,coeffForm_eval,hx,hz,sub_zero] at h₂
  simp only [Form.eval_sub,Form.eval_add,Form.eval_mul,h₁,h₂,mul_zero,add_zero,
    zero_sub,neg_eq_zero] at hh
  change ((1:ℤ):K) = 0 at hh
  norm_num at hh

set_option maxHeartbeats 1800000 in
theorem reduced (h : Mark f t) : ∃ g, GD.Jet 1 3 8 f g ∧ minor g ≠ 0 := by
  cases h with
  | positive t hh =>
    refine ⟨family 12 1 t,root (by decide) (by decide),?_⟩
    exact numerical (m := 20) (n := 21)
      [25,6,23,19,5,0,18,2,27,8,1,22,1,10,9,27,8,18,27,24,8,14,25,10,17,25,15,24,18]
      [25,22]
      [0,0,0,0,0,0,0,0,0,15,12,27,19,23,23,22,2,21,3,8,6,23,0,0,0,0,0,0,0,28]
      [7,25,27] 1 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | negative t hh =>
    refine ⟨family 20 1 t,root (by decide) (by decide),?_⟩
    exact numerical (m := 14) (n := 21)
      [1,21,8,7,18,15,3,6,16,0,3,5,24,21,25,26,20,19,6,3,12,8,2,0,4,26,3,28,14]
      [27,1]
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,19,15,23,18,21,16,0,0,0,0,0,0,0,28]
      [1,8,27] 1 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | mixed t _ _ hh =>
    refine ⟨family 12 20 t,root (by decide) (by decide),?_⟩
    exact numerical (m := 20) (n := 14)
      [25,4,10,12,6,7,24,27,28,9,17,2,27,14]
      [3,12,0,24,19,1,16,6,19,12,9,25]
      [0,0,0,0,0,0,0,0,0,1,10,24,7,28,18]
      [7,7,10,5,18,18,24,27,14,27,7,9,1] 0 (by simpa using hh)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end J2.Eleven375
