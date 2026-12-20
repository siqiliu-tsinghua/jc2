module

public import J2.Check.Wide.Test

/-! # Compact input for wide coefficient words -/

@[expose] public section
namespace J2.Check.Wide

open Polynomial

/-- Spread blocks of eleven-bit digits apart in logarithmically many steps.
Only the digit bound of the result matters to the checker. -/
def spread (size : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | n+1, w =>
    let j := 2^n
    let pat := (base^size-1)/(base^j-1)*(2^(11*j)-1)
    spread size n ((w ||| (w <<< (181*j))) &&& pat)

def decode (n w : ℕ) : Word :=
  let a := spread (2^n) n w
  if (a &&& (stripe (2^n)*2047)) == a then (a,2^n*2047) else lit 0

def read (w : ℕ) : Word :=
  if w < 2048 then lit w else
  if w < 2^88 then decode 3 w else
  if w < 2^1408 then decode 7 w else decode 10 w

theorem stripe_succ (n : ℕ) : stripe (n+1)*2047 = 2047 + base*(stripe n*2047) := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem bounded {n w : ℕ} (he : w &&& (stripe n*2047) = w) :
    ∃ f : Polynomial ℕ, f.eval base = w ∧ f.eval 1 ≤ n*2047 := by
  induction n generalizing w with
  | zero =>
    have : w = 0 := by simpa [stripe] using he.symm
    exact ⟨0,by simp [this]⟩
  | succ n ih =>
    have hl : 2047 < base := by decide
    have hs : w % base ≤ 2047 := by
      have hh := congrArg (· % base) he
      rw [show (w &&& (stripe (n+1)*2047)) % base =
        (w%base &&& ((stripe (n+1)*2047)%base)) from Nat.and_mod_two_pow (n := 192),
        stripe_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : w / base &&& (stripe n*2047) = w / base := by
      have hh := congrArg (· >>> 192) he
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^192 from rfl,stripe_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hl,zero_add] at hh
      exact hh
    obtain ⟨f,hf,hg⟩ := ih ht
    refine ⟨C (w%base)+X*f,?_,?_⟩
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,hf,Nat.mod_add_div]
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul]
      omega

variable {K : Type*} [Field K]

theorem decode_ok (t : K) (n w : ℕ) : ∃ u, Encodes t (decode n w) u := by
  unfold decode
  dsimp only
  split
  · rename_i he
    obtain ⟨f,hf,hg⟩ := bounded (beq_iff_eq.mp he)
    exact ⟨_,f,hf,hg,rfl⟩
  exact ⟨_,constant t 0⟩

theorem read_ok (t : K) (w : ℕ) : ∃ u, Encodes t (read w) u := by
  unfold read
  split
  · exact ⟨_,constant t w⟩
  split
  · exact decode_ok t _ _
  split <;> exact decode_ok t _ _

end J2.Check.Wide
