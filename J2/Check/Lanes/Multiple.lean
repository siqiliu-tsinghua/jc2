module

public import J2.Check.Lanes.Mask

/-! # Small-characteristic polynomial identities modulo a known relation

The quotient estimate is only a hint. The kernel checks the digit bound on that
hint and the coefficientwise divisibility of the whole identity. In particular,
the argument does not need an irreducibility test or an inverse in a quotient.
-/

@[expose] public section
namespace J2.Check.Lanes.Multiple
open Packed

variable {K : Type*} [Field K] {x a b : K} {w u v n p : ℕ}

def stripe255 (n : ℕ) := stripe n * 255
def small (n w : ℕ) := (w &&& stripe255 n) == w

theorem stripe255_succ (n : ℕ) : stripe255 (n+1) = 255 + base*stripe255 n := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [stripe255,stripe255,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem of_small (x : K) (h : small n w = true) :
    ∃ a : K, ∃ s ≤ n*255, Encodes x (w,s) a := by
  rw [small,beq_iff_eq] at h
  induction n generalizing w with
  | zero =>
    have hw : w = 0 := by simpa [stripe255,stripe] using h.symm
    subst w
    exact ⟨_,0,by simp,constant x 0⟩
  | succ n ih =>
    have hs : w % base ≤ 255 := by
      have hh := congrArg (· % base) h
      rw [show (w &&& stripe255 (n+1)) % base = (w%base &&& (stripe255 (n+1)%base)) from
        Nat.and_mod_two_pow (n := 64),stripe255_succ,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 255 < base)] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : small n (w/base) = true := by
      have hh := congrArg (· >>> 64) h
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^64 from rfl,stripe255_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 255 < base),zero_add] at hh
      exact beq_iff_eq.mpr hh
    obtain ⟨a,s,hb,he⟩ := ih (show (w/base &&& stripe255 n) = w/base from beq_iff_eq.mp ht)
    have hh := (constant x (w%base)).add ((variable_word x).mul he)
    simp only [lit,plus,prod,indet,Nat.mod_add_div,one_mul] at hh
    exact ⟨_,_,by omega,hh⟩

structure Plan where
  degree : ℕ
  modulus : Word
  reciprocal : ℕ

/-- Keep the three portions of every lane separate while estimating residues.
Any overflow, inaccurate estimate or bad reciprocal must pass the final test. -/
def reduce (p w : ℕ) :=
  let mask := stripe 96 * (2^22-1)
  let v := (w &&& mask) + (2^22%p)*((w >>> 22) &&& mask) +
    (2^44%p)*((w >>> 44) &&& (stripe 96 * (2^20-1)))
  let q := ((v*((2^36+p-1)/p)) >>> 36) &&& (stripe 96 * (2^28-1))
  v - p*q

def hint (c : Plan) (p w : ℕ) :=
  let hi := reduce p (w >>> (64*c.degree))
  reduce p ((hi*c.reciprocal) >>> (64*95))

def check (c : Plan) (p : ℕ) (a : Word) : Bool :=
  let q := hint c p a.1
  a.2 + (96*255)*c.modulus.2 < base && small 96 q &&
    fast p 96 (a.1 + q*c.modulus.1)

variable {c : Plan} {y : Word} [CharP K p]

theorem zero (h : Encodes x c.modulus 0) (ha : Encodes x y a) (hp : p ≤ 256)
    (he : check c p y = true) : a = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨b,s,hs,hq⟩ := of_small x he.1.2
  obtain ⟨f,hw,ht,hv⟩ := ha.add (hq.mul h)
  have hl : f.eval 1 < base := by
    rw [ht]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _) he.1.1
  have hd := fast_byte hp he.2
  change f.eval base = y.1 + hint c p y.1 * c.modulus.1 at hw
  rw [← hw] at hd
  simpa only [hv,mul_zero,add_zero] using eval_zero x f hl hd

end J2.Check.Lanes.Multiple
