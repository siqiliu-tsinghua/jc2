module

public import J2.Check.Packed

/-! # Wide carry-free evaluation for certificates over larger prime fields

The width is chosen for products of several reduced equations and their
multipliers. The second component bounds the sum of all the coefficients.
-/

@[expose] public section
namespace J2.Check.Wide
open Polynomial

def base : ℕ := 2^192
abbrev Word := ℕ × ℕ

def lit (a : ℕ) : Word := (a,a)
def indet : Word := (base,1)
def plus (a b : Word) : Word := (a.1+b.1,a.2+b.2)
def prod (a b : Word) : Word := (a.1*b.1,a.2*b.2)

def divisible (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => a == 0
  | n+1, a => a == 0 || (a%base%p == 0 && divisible p n (a/base))



variable {K : Type*} [Field K] {t u v : K} {a b : Word} {p : ℕ}

def Encodes (t : K) (a : Word) (u : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval base = a.1 ∧ f.eval 1 ≤ a.2 ∧ f.eval₂ (Nat.castRingHom K) t = u

theorem constant (t : K) (i : ℕ) : Encodes t (lit i) i :=
  ⟨Polynomial.C i,by simp [lit],by simp [lit],by simp⟩

theorem variable_word (t : K) : Encodes t indet t := ⟨X,eval_X,le_of_eq eval_X,eval₂_X _ _⟩

theorem Encodes.add (ha : Encodes t a u) (hb : Encodes t b v) : Encodes t (plus a b) (u+v) := by
  obtain ⟨f,h₁,h₂,rfl⟩ := ha
  obtain ⟨g,s,s',rfl⟩ := hb
  exact ⟨f+g,by rw [Polynomial.eval_add,h₁,s]; rfl,by rw [Polynomial.eval_add]; exact Nat.add_le_add h₂ s',eval₂_add _ _⟩

theorem Encodes.mul (ha : Encodes t a u) (hb : Encodes t b v) : Encodes t (prod a b) (u*v) := by
  obtain ⟨f,h,h',rfl⟩ := ha
  obtain ⟨g,s,s',rfl⟩ := hb
  exact ⟨f*g,by rw [Polynomial.eval_mul,h,s]; rfl,by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul h' s',eval₂_mul _ _⟩

theorem base_zero (f : Polynomial ℕ) (h : f.eval base = 0) : f = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add,Nat.add_eq_zero_iff] at h
    rw [hf h.1,hg h.2,zero_add]
  | monomial n i =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.eval_mul,eval_C,eval_pow,eval_X] at h
    have := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by decide : base ≠ 0))
    simp [this]

variable [CharP K p]

theorem eval_zero (t : K) (f : Polynomial ℕ) {n : ℕ}
    (h : f.eval 1 < base) (hd : divisible p n (f.eval base) = true) :
    f.eval₂ (Nat.castRingHom K) t = 0 := by
  induction n generalizing f with
  | zero =>
    rw [divisible,beq_iff_eq] at hd
    rw [base_zero f hd,eval₂_zero]
  | succ n ih =>
    rw [divisible,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,beq_iff_eq] at hd
    rcases hd with hd|⟨hr,hd⟩
    · rw [base_zero f hd,eval₂_zero]
    obtain ⟨i,g,rfl⟩ := Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    have hi : i < base := by omega
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi] at hr
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hi,zero_add] at hd
    have hv : (i:K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero hr)
    rw [eval₂_add,eval₂_C,eval₂_mul,ih g (by omega) hd,mul_zero,add_zero]
    exact hv

def low : ℕ := 2^181-1
def stripe (n : ℕ) := (base^n-1)/(base-1)
def mask (n : ℕ) := stripe n*low

def fast (p n w : ℕ) : Bool :=
  let q := w/p
  p*q == w && (q &&& mask n) == q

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

theorem mask_succ (n : ℕ) : mask (n+1) = low + base*mask n := by
  have he : base^(n+1) = (1+base*stripe n)*(base-1)+1 := by
    rw [pow_succ',← stripe_equation n,add_mul,one_mul,mul_assoc,mul_add,mul_one]
    have hb : 1 ≤ base := by decide
    omega
  rw [mask,mask,stripe,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1),
    add_mul,one_mul,mul_assoc]

theorem divisible_of_mask {n p w : ℕ} (hp : p ≤ 2048) (he : w &&& mask n = w) :
    divisible p n (p*w) = true := by
  induction n generalizing w with
  | zero =>
    have h : w = 0 := by simpa [mask,stripe] using he.symm
    simp [h,divisible]
  | succ n ih =>
    have hl : low < base := by decide
    have hs : w % base ≤ low := by
      have hh := congrArg (· % base) he
      rw [show (w &&& mask (n+1)) % base = (w%base &&& (mask (n+1)%base)) from
        Nat.and_mod_two_pow (n := 192),mask_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at hh
      rw [← hh]
      exact Nat.and_le_right
    have ht : w / base &&& mask n = w / base := by
      have hh := congrArg (· >>> 192) he
      rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        ← show base = 2^192 from rfl,mask_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hl,zero_add] at hh
      exact hh
    have hb : p*(w % base) < base :=
      (Nat.mul_le_mul hp hs).trans_lt (by decide : 2048 * low < base)
    have hw : p*w = p*(w % base)+base*(p*(w/base)) := by
      rw [mul_left_comm base,← mul_add,Nat.mod_add_div]
    rw [divisible,hw,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mul_mod_right,
      Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hb,zero_add,ih ht]
    simp

theorem fast_ok {p n w : ℕ} (hp : p ≤ 2048) (h : fast p n w = true) :
    divisible p n w = true := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1 ▸ divisible_of_mask hp h.2

def test (p : ℕ) (a : Word) := a.2 < base && fast p 1024 a.1

theorem Encodes.zero (ha : Encodes t a u) (hp : p ≤ 2048) (he : test p a = true) : u = 0 := by
  obtain ⟨f,h₁,h₂,rfl⟩ := ha
  rw [test,Bool.and_eq_true,decide_eq_true_eq,← h₁] at he
  exact eval_zero t f (h₂.trans_lt he.1) (fast_ok hp he.2)

end J2.Check.Wide
