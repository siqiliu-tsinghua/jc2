module

public import J2.Check.Packed

/-! # A carry-free divisibility test for long vectors over small prime fields -/

@[expose] public section
namespace J2.Check.Lanes
open Polynomial Packed

/-- A byte suffices for all moduli up to 256. Smaller moduli keep two extra bits. -/
def low (p : ℕ) : ℕ := if p ≤ 64 then 2^58-1 else 2^56-1
def stripe (n : ℕ) := (base^n-1)/(base-1)
def mask (p n : ℕ) := stripe n*low p

def fast (p n w : ℕ) : Bool :=
  let q := w/p
  p*q == w && (q &&& mask p n) == q

theorem stripe_equation (n : ℕ) : stripe n*(base-1)+1 = base^n := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
      rw [pow_succ',← ih]
      rw [add_mul,one_mul,mul_assoc,mul_add,mul_one]
      have hb : 1 ≤ base := by decide
      omega
    rw [stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1)]

theorem mask_succ (p n : ℕ) : mask p (n+1) = low p + base*mask p n := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [mask,mask,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem divisible_of_mask {n p w : ℕ} (hp : p ≤ 256) (he : w &&& mask p n = w) :
    divisible p n (p*w) = true := by
  induction n generalizing w with
  | zero =>
    have h : w = 0 := by simpa [mask,stripe] using he.symm
    simp [h,divisible]
  | succ n ih =>
    have hl : low p < base := by unfold low; split <;> decide
    have hs : w % base ≤ low p := by
      have hh := congrArg (· % base) he
      rw [show (w &&& mask p (n+1)) % base = (w%base &&& (mask p (n+1)%base)) from
        Nat.and_mod_two_pow (n := 64),mask_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : w / base &&& mask p n = w / base := by
      have hh := congrArg (· >>> 64) he
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^64 from rfl,mask_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,zero_add] at hh
      exact hh
    have hb : p*(w % base) < base :=
      by
        unfold low at hs
        split at hs
        · exact (Nat.mul_le_mul (by assumption : p ≤ 64) hs).trans_lt (by decide : 64*(2^58-1) < base)
        exact (Nat.mul_le_mul hp hs).trans_lt (by decide : 256*(2^56-1) < base)
    have hw : p*w = p*(w % base)+base*(p*(w/base)) := by
      rw [mul_left_comm base,← mul_add,Nat.mod_add_div]
    rw [divisible,hw,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mul_mod_right,
      Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hb,zero_add,ih ht]
    simp

theorem fast_byte {p n w : ℕ} (hp : p ≤ 256) (h : fast p n w = true) :
    divisible p n w = true := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1 ▸ divisible_of_mask hp h.2

theorem fast_ok {p n w : ℕ} (hp : p ≤ 64) (h : fast p n w = true) :
    divisible p n w = true :=
  fast_byte (by omega) h

end J2.Check.Lanes
