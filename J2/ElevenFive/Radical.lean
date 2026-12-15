module

public import J2.ElevenFive.PositiveSupport
public import J2.ElevenFive.NegativeSupport
public import J2.ElevenFive.MixedSupport
public import J2.ElevenFive.Fourth

/-! # Removing repeated factors of the angular equations before the ordinary tests -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial Check.Lanes

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


namespace Ordinary

def tagged : List ℤ → ℕ → Check.Sum
  | [], _ => []
  | a::l, i => (2^i,a)::tagged l (i+1)

theorem tagged_eval (σ : ℕ → K) (l : List ℤ) (i : ℕ) :
    Check.eval σ (tagged l i) = (σ 2)^i * Form.eval ⟨σ 2,0,σ⟩ (horner l) := by
  induction l generalizing i with
  | nil =>
    rw [tagged,Check.eval,horner,Form.eval_ofNat,Nat.cast_zero,mul_zero]
  | cons a l ih =>
    rw [tagged,Check.eval,Check.value_pow,Check.value_prime _ (by decide),ih,horner,
      Form.eval_add,Form.eval_int,Form.eval_mul,Form.eval_fst,pow_succ]
    ring

variable [CharP K 29]

theorem pair {σ : ℕ → K} {i j m : ℕ} (l q : List ℤ)
    (he : (family m 21 (σ 2)).coeff 29 = (σ 2)^29)
    (hc : Form.test 29 (coeffForm m 21 29 - Form.power .fst 29 +
      Form.power .fst i * Form.power (horner [1,-2,1]) j * horner l) = true)
    (hd : Form.test 29 (horner l - (Form.fst - 1)*horner q) = true) :
    Check.eval σ (tagged l 1) = 0 := by
  let e : Form.Env K := ⟨σ 2,0,σ⟩
  have h := Form.verified e (by decide : 0 < 29) (by decide) hc
  have hv : Form.eval e (horner [1,-2,1]) = (σ 2-1)^2 := by
    norm_num [horner,Form.eval,e]
    ring
  rw [Form.eval_add,Form.eval_sub,coeffForm_eval,Form.eval_power,Form.eval_fst,
    show e.x = σ 2 from rfl,he,sub_self,zero_add,Form.eval_mul,Form.eval_mul,Form.eval_power,
    Form.eval_power,Form.eval_fst,hv] at h
  rw [tagged_eval]
  change (σ 2)^1 * Form.eval e (horner l) = 0
  by_cases hz : σ 2 = 0
  · rw [hz,pow_one,zero_mul]
  by_cases hu : σ 2 = 1
  · have hw := Form.verified e (by decide : 0 < 29) (by decide) hd
    rw [Form.eval_sub,Form.eval_mul,Form.eval_sub,Form.eval_fst,Form.eval_ofNat,Nat.cast_one,
      show e.x = σ 2 from rfl,hu,sub_self,zero_mul,sub_zero] at hw
    rw [hw,mul_zero]
  have hn := mul_ne_zero (pow_ne_zero i hz) (pow_ne_zero j (pow_ne_zero 2 (sub_ne_zero.mpr hu)))
  rw [(mul_eq_zero.mp h).resolve_left hn,mul_zero]

theorem positive (σ : ℕ → K) (he : (family 20 21 (σ 2)).coeff 29 = (σ 2)^29) :
    Check.eval σ Positive.modulus = 0 :=
  pair (i := 9) (j := 6) [14,11,22,18,2,16,20,12,1] [15,4,11,22,20,4,13,1] he
    (by decide +kernel) (by decide +kernel)

theorem negative (σ : ℕ → K) (he : (family 14 21 (σ 2)).coeff 29 = (σ 2)^29) :
    Check.eval σ Negative.modulus = 0 :=
  pair (i := 15) (j := 3) [24,9,27,20,10,27,21,6,1] [5,25,27,7,26,28,7,1] he
    (by decide +kernel) (by decide +kernel)

theorem mixed (σ : ℕ → K) (hn : σ 2 ≠ 0) (he : (family 20 14 (σ 2)).coeff 29 = 0) :
    Check.eval σ Mixed.modulus = 0 := by
  let e : Form.Env K := ⟨σ 2,0,σ⟩
  let l : List ℤ := [21,7,11,2,8,1]
  have h := Form.verified e (by decide : 0 < 29) (by decide)
    (f := coeffForm 20 14 29 - Form.int 18 * Form.power .fst 9 * horner l) (by decide +kernel)
  rw [Form.eval_sub,coeffForm_eval,show e.x = σ 2 from rfl,he,zero_sub,neg_eq_zero,
    Form.eval_mul,Form.eval_mul,Form.eval_power,Form.eval_fst,Form.eval_int] at h
  have ha : (18:K) ≠ 0 := Good.natCast_nonzero (p := 29) (by decide : 0 < 18) (by decide)
  push_cast at h
  change Check.eval σ (tagged l 0) = 0
  rw [tagged_eval,pow_zero,one_mul]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (pow_ne_zero 9 hn))

end Ordinary

end J2.ElevenFive
