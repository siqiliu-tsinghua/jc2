module

public import J2.Check.Lanes.Mask

/-! # Decoding packed polynomial witnesses in logarithmically many passes -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Bands
open Check.Packed Check.Lanes
variable {K : Type*} [Field K] {w n : ℕ}

def mask (n : ℕ) := stripe n*63

theorem mask_succ (n : ℕ) : mask (n+1) = 63 + base*mask n := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [mask,mask,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

/-- Any number passing the mask represents a polynomial with at most
256 coefficients from 0 through 63. Its coefficient sum is the residue
modulo 2⁶⁴−1. -/
theorem masked (t : K) (hn : n ≤ 256) (he : w &&& mask n = w) :
    w%(base-1) ≤ n*63 ∧ ∃ x, Encodes t (w,w%(base-1)) x := by
  induction n generalizing w with
  | zero =>
    have h : w = 0 := by simpa [mask,stripe] using he.symm
    rw [h]
    exact ⟨by decide,0,word_zero t⟩
  | succ n ih =>
    have hl : w%base ≤ 63 := by
      have hh := congrArg (· % base) he
      rw [show (w &&& mask (n+1)) % base = (w%base &&& (mask (n+1)%base)) from
        Nat.and_mod_two_pow (n := 64),mask_succ,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 63 < base)] at hh
      rw [← hh]
      exact Nat.and_le_right
    have hr : (w/base) &&& mask n = w/base := by
      have hh := congrArg (· >>> 64) he
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^64 from rfl,mask_succ,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt (by decide : 63 < base),zero_add] at hh
      exact hh
    obtain ⟨hb,u,hu⟩ := ih (by omega) hr
    have hs : w%(base-1) = w%base+(w/base)%(base-1) := by
      have hm : 256*63 < base-1 := by decide
      conv_lhs => lhs; rw [← Nat.mod_add_div w base]
      rw [Nat.add_mod,Nat.mul_mod,show base%(base-1) = 1 by decide,one_mul,Nat.mod_mod,
        Nat.mod_eq_of_lt (show w%base < base-1 by omega),Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega,?_⟩
    have hh := (constant t (w%base)).add ((variable_word t).mul hu)
    rw [plus,prod,indet,lit,Nat.mod_add_div,one_mul,← hs] at hh
    exact ⟨_,hh⟩

/-- Separate the halves of every packed block. We use this operation
only to select witnesses. Their validity follows from the mask and the
subsequent polynomial checks. -/
def split (n k w : ℕ) :=
  (w*(2^(58*k)+1)) &&& ((base^n-1)/(base^k-1)*(2^(6*k)-1))

def expand (n : ℕ) (w : ℕ) :=
  let u := if n = 256 then split n 128 w else w
  let v := split n 16 (split n 32 (split n 64 u))
  split n 2 (split n 4 (split n 8 v)) * (2^58+1) &&& mask n

def load (n i : ℕ) : Word := (expand n i, expand n i % (base-1))

theorem load_ok (t : K) (hn : n ≤ 256) (i : ℕ) :
    ∃ x, Encodes t (load n i) x := by
  exact (masked t hn (w := expand n i) (by rw [expand,Nat.and_assoc,Nat.and_self])).2

end Bands

end J2.Octuple363
