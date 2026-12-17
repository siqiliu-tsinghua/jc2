module

public import J2.Check.Packed

/-! # A simultaneous divisibility check for base-2^32 digits

The low 26 bits of each quotient digit suffice when the divisor is 37.
Testing all the other bits at once avoids traversing long strings of zeroes. -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial

abbrev Word := ℕ × ℕ

def radix : ℕ := 2^32
def small : ℕ := 2^26-1
def mask (n : ℕ) := (radix^n-1)/(radix-1)*small

def valid (n : ℕ) (w : Word) : Bool :=
  decide (w.2 < radix) && w.1%37 == 0 && ((w.1/37) &&& mask n) == w.1/37

def plus (u v : Word) : Word := (u.1+v.1,u.2+v.2)
def times (u v : Word) : Word := (u.1*v.1,u.2*v.2)
def atom (i a : ℕ) : Word := (a <<< (32*i),a)

private theorem mask_succ (n : ℕ) : mask (n+1) = small + radix*mask n := by
  have hh : (radix-1) ∣ radix^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := Nat.one_le_pow n radix (by decide)
      rw [pow_succ]
      obtain ⟨a,ha⟩ := ih
      exact ⟨1+radix*a,by rw [mul_add,mul_one,mul_left_comm,← ha]; unfold radix at *;omega⟩
  have hr : 0 < radix-1 := by decide
  unfold mask
  suffices (radix^(n+1)-1)/(radix-1) = 1 + radix*((radix^n-1)/(radix-1)) by
    rw [this]; ring
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [mul_add,mul_one,mul_left_comm,Nat.mul_div_cancel' hh,
    Nat.mul_div_cancel' (show (radix-1) ∣ radix^(n+1)-1 by
      have hu := Nat.one_le_pow n radix (by decide)
      rw [pow_succ]
      obtain ⟨a,ha⟩ := hh
      exact ⟨1+radix*a,by rw [mul_add,mul_one,mul_left_comm,← ha]; unfold radix at *;omega⟩)]
  have := Nat.one_le_pow n radix (by decide)
  rw [pow_succ]; unfold radix at *; omega

private theorem mask_drop {n b : ℕ} (h : b &&& mask (n+1) = b) :
    37*(b%radix) < radix ∧ (b/radix) &&& mask n = b/radix := by
  have ht : small < radix := by decide
  have lo := congrArg (·%radix) h
  have hi := congrArg (·/radix) h
  unfold radix at lo hi
  rw [mask_succ,Nat.and_mod_two_pow,← show radix = 2^32 from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht] at lo
  rw [mask_succ,Nat.and_div_two_pow,← show radix = 2^32 from rfl,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ht,zero_add] at hi
  change _ &&& (2^26-1) = _ at lo
  rw [Nat.and_two_pow_sub_one_eq_mod] at lo
  have ha : b%radix < 2^26 := lo ▸ Nat.mod_lt _ (by decide)
  exact ⟨by unfold radix at ha ⊢; omega,hi⟩

variable {K : Type*} [CommRing K]

def WordFor (w : Word) (t u : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval radix = w.1 ∧ f.eval 1 = w.2 ∧
    f.eval₂ (Nat.castRingHom K) t = u

theorem for_atom (t : K) (i a : ℕ) : WordFor (atom i a) t ((a:K)*t^i) := by
  refine ⟨C a*X^i,?_,?_,?_⟩
  · simp [atom,radix,Nat.shiftLeft_eq,pow_mul]
  · simp [atom]
  simp

theorem WordFor.plus {u v : Word} {t a b : K} (h : WordFor u t a) (g : WordFor v t b) :
    WordFor (Angle.plus u v) t (a+b) := by
  obtain ⟨f,h₁,h₂,rfl⟩ := h
  obtain ⟨g,k₁,k₂,rfl⟩ := g
  exact ⟨f+g,by rw [eval_add,h₁,k₁]; rfl,by rw [eval_add,h₂,k₂]; rfl,eval₂_add ..⟩

variable [CharP K 37]

private theorem zero_value (t : K) (f : Polynomial ℕ) {n b : ℕ}
    (h : f.eval 1 < radix) (he : f.eval radix = 37*b)
    (hb : b &&& mask n = b) : f.eval₂ (Nat.castRingHom K) t = 0 := by
  induction n generalizing f b with
  | zero =>
    simp [mask] at hb
    rw [← hb,mul_zero] at he
    suffices f = 0 by rw [this,eval₂_zero]
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [eval_add,Nat.add_eq_zero_iff] at he
      rw [eval_add] at h
      rw [hf (by omega) he.1,hg (by omega) he.2,add_zero]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X] at he
      have := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by decide : radix ≠ 0))
      simp [this]
  | succ n ih =>
    obtain ⟨hl,hh⟩ := mask_drop hb
    obtain ⟨i,g,rfl⟩ := Check.Packed.split f
    rw [eval_add,eval_C,eval_mul,eval_X,one_mul] at h
    rw [eval_add,eval_C,eval_mul,eval_X] at he
    have he' : i+radix*g.eval radix = 37*(b%radix)+radix*(37*(b/radix)) := by
      rw [he,add_comm (37*_),mul_left_comm,← mul_add,Nat.div_add_mod]
    have hz : i = 37*(b%radix) := by
      have ht := congrArg (·%radix) he'
      rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : i < radix),Nat.mod_eq_of_lt hl] at ht
    rw [hz,add_left_cancel_iff] at he'
    have hg := Nat.eq_of_mul_eq_mul_left (by decide : 0 < radix) he'
    rw [eval₂_add,eval₂_C,eval₂_mul,ih g (by omega) hg hh,mul_zero,add_zero,hz,
      map_mul,show Nat.castRingHom K 37 = 0 from CharP.cast_eq_zero K 37,zero_mul]

theorem WordFor.zero {w : Word} {t u : K} {n : ℕ} (h : WordFor w t u)
    (hd : valid n w = true) : u = 0 := by
  obtain ⟨f,hf,h₁,rfl⟩ := h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
  exact zero_value t f (h₁.trans_lt hd.1.1)
    (hf.trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd.1.2)).symm) hd.2

end J2.Mother26.Angle
