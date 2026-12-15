module

public import J2.Check.Lanes.Mask

/-! # Parallel modular reduction in carry-free 64-bit digits -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {a b n w p : ℕ}

/-- Quotients are recovered in the high 29 bits of each 64-bit digit.
The multiplier rounds up, with an error strictly less than 1/p. -/
def factor (p : ℕ) := 2^35/p + 1

def cut (n k : ℕ) := Check.Lanes.stripe n * (2^k-1)

theorem cut_succ (n k : ℕ) : cut (n+1) k = (2^k-1)+base*cut n k := by
  have he : base^(n+1) = (1+base*Check.Lanes.stripe n)*(base-1)+1 := by
    rw [pow_succ',← Check.Lanes.stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [cut,cut,Check.Lanes.stripe,Check.Lanes.stripe,he,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by decide : 0 < base-1),add_mul,one_mul,mul_assoc]
  rfl

theorem cut_zero (k : ℕ) : cut 0 k = 0 := by simp [cut,Check.Lanes.stripe]

theorem cut_digit (w n k : ℕ) (hk : k ≤ 64) :
    w &&& cut (n+1) k = w%(2^k)+base*(w/base &&& cut n k) := by
  have hl : 2^k-1 < base := by
    have : 2^k ≤ base := Nat.pow_le_pow_right (by decide) hk
    have : 0 < base := by decide
    omega
  have hr : (w &&& cut (n+1) k)%base = w%(2^k) := by
    rw [show (w &&& cut (n+1) k)%base = w%base &&& (cut (n+1) k%base) from
      Nat.and_mod_two_pow (n := 64),
      cut_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd w (pow_dvd_pow _ hk)
  have hs : (w &&& cut (n+1) k)/base = w/base &&& cut n k := by
    rw [show (w &&& cut (n+1) k)/base = (w &&& cut (n+1) k) >>> 64 from
      (Nat.shiftRight_eq_div_pow _ _).symm,Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,← show base = 2^64 from rfl,
      cut_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,zero_add]
  rw [← hr,← hs,Nat.mod_add_div]

theorem reciprocal (hp : 1 < p) (hq : p ≤ 64) (ha : a < 2^29) :
    a*factor p < base ∧ a*factor p/2^35 = a/p := by
  have hp' : 0 < p := by omega
  have hv : factor p ≤ 2^34+1 := by
    have : 2^35/p ≤ 2^35/2 := Nat.div_le_div_left hp (by decide)
    unfold factor; omega
  have hm : 2^35 ≤ p*factor p := by
    rw [factor,mul_add,mul_one]
    have := Nat.mod_add_div (2^35) p
    have := Nat.mod_lt (2^35) hp'
    omega
  have hu : p*factor p ≤ 2^35+p := by
    rw [factor,mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have hz : a*p < 2^35 :=
    (Nat.mul_lt_mul_of_pos_right ha hp').trans_le ((Nat.mul_le_mul_left _ hq).trans (by decide))
  refine ⟨(Nat.mul_le_mul (by omega : a ≤ 2^29-1) hv).trans_lt (by decide),?_⟩
  apply Nat.div_eq_of_lt_le
  · calc
      a/p*2^35 ≤ a/p*(p*factor p) := Nat.mul_le_mul_left _ hm
      _ ≤ a*factor p := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hn := Nat.lt_mul_div_succ a hp'
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  calc
    p*(a*factor p) = a*(p*factor p) := by ring
    _ ≤ a*(2^35+p) := Nat.mul_le_mul_left _ hu
    _ < (a+1)*2^35 := by rw [mul_add,add_mul,one_mul]; omega
    _ ≤ (p*(a/p+1))*2^35 := Nat.mul_le_mul_right _ hn
    _ = p*((a/p+1)*2^35) := by ring

def quot (p n w : ℕ) := ((w*factor p) >>> 35) &&& cut n 29

def normalize (p n w : ℕ) := w-p*quot p n w

theorem quot_succ (hp : 1 < p) (hq : p ≤ 64) (ha : a < 2^29) (n w : ℕ) :
    quot p (n+1) (a+base*w) = a/p+base*quot p n w := by
  obtain ⟨ha',hv⟩ := reciprocal hp hq ha
  unfold quot
  rw [cut_digit _ _ _ (by decide),Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,show 2^35*base = base*2^35 by decide,← Nat.div_div_eq_div_mul,
    add_mul,mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt ha',
    zero_add]
  have hx : base*(w*factor p) = 2^35*(2^29*(w*factor p)) :=
    by rw [← mul_assoc (2^35)]; rfl
  rw [hx,Nat.add_mul_div_left _ _ (by decide),hv,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((Nat.div_le_self a p).trans_lt ha)]

theorem fits {f : Polynomial ℕ} (hp : 1 < p) (hq : p ≤ 64) (hf : f.eval 1 < 2^29) (n : ℕ) :
    p*quot p n (f.eval base) ≤ f.eval base := by
  induction n generalizing f with
  | zero => simp [quot,cut_zero]
  | succ n ih =>
    obtain ⟨i,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hf
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,quot_succ hp hq (by omega),
      mul_add,mul_left_comm p base]
    exact Nat.add_le_add (Nat.mul_div_le ..) (Nat.mul_le_mul_left _ (ih (by omega)))

theorem normalize_succ {f : Polynomial ℕ} (hp : 1 < p) (hq : p ≤ 64) (ha : a < 2^29)
    (hf : f.eval 1 < 2^29) (n : ℕ) :
    normalize p (n+1) (a+base*f.eval base) = a%p+base*normalize p n (f.eval base) := by
  have hv := Nat.mul_le_mul_left base (fits hp hq hf n)
  have ha' := Nat.mod_add_div a p
  rw [normalize,normalize,quot_succ hp hq ha,mul_add,mul_left_comm p base,Nat.mul_sub]
  omega

end J2.Dense
