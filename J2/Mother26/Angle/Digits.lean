module

public import J2.Check.Packed

/-! # A simultaneous divisibility check for binary digits

Leave six guard bits in every quotient digit since the divisor is 37.
Testing all the guard bits at once avoids traversing long strings of zeroes.
The homogeneous computations use 32 bits and the final Bézout identity
uses wider digits to accommodate products of unreduced coefficients. -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial

abbrev Word := ℕ × ℕ
def plus (u v : Word) : Word := (u.1+v.1,u.2+v.2)
def times (u v : Word) : Word := (u.1*v.1,u.2*v.2)
def atom (i a : ℕ) : Word := (a <<< (32*i),a)

def radix (k : ℕ) := 2^(k+6)
def mask (k n : ℕ) := (radix k^n-1)/(radix k-1)*(2^k-1)

def fits (k n : ℕ) (w : Word) : Bool :=
  decide (w.2 < radix k) && w.1%37 == 0 && ((w.1/37) &&& mask k n) == w.1/37

abbrev valid := fits 26

variable {k : ℕ}

theorem radix_pos (k : ℕ) : 0 < radix k := by unfold radix; positivity

private theorem mask_succ (k n : ℕ) : mask k (n+1) = 2^k-1 + radix k*mask k n := by
  have hr : 0 < radix k-1 := by
    unfold radix
    rw [pow_add]
    have : 0 < 2^k := by positivity
    omega
  have hs (i : ℕ) : radix k^(i+1)-1 = radix k-1 + radix k*(radix k^i-1) := by
    rw [pow_succ',Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left (radix k) (Nat.one_le_pow i _ (radix_pos k))
    rw [mul_one] at this
    omega
  have hd (i : ℕ) : radix k-1 ∣ radix k^i-1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hs]; exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)
  unfold mask
  suffices (radix k^(n+1)-1)/(radix k-1) = 1 + radix k*((radix k^n-1)/(radix k-1)) by
    rw [this]; ring
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [mul_add,mul_one,mul_left_comm,Nat.mul_div_cancel' (hd n),
    Nat.mul_div_cancel' (hd (n+1)),hs]

private theorem mask_drop {n b : ℕ} (h : b &&& mask k (n+1) = b) :
    37*(b%radix k) < radix k ∧ (b/radix k) &&& mask k n = b/radix k := by
  have ht : 2^k-1 < radix k := by
    unfold radix
    rw [pow_add]
    have : 0 < 2^k := by positivity
    omega
  have lo := congrArg (·%radix k) h
  have hi := congrArg (·/radix k) h
  unfold radix at lo hi
  rw [mask_succ,Nat.and_mod_two_pow,← show radix k = 2^(k+6) from rfl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.and_two_pow_sub_one_eq_mod] at lo
  rw [mask_succ,Nat.and_div_two_pow,← show radix k = 2^(k+6) from rfl,
    Nat.add_mul_div_left _ _ (radix_pos k),Nat.div_eq_of_lt ht,zero_add] at hi
  have ha : b%radix k < 2^k := lo ▸ Nat.mod_lt _ (by positivity)
  exact ⟨by rw [show radix k = 2^k*64 by norm_num [radix,pow_add]] at ha ⊢; omega,hi⟩

variable {K : Type*} [CommRing K]

def Packed (k : ℕ) (w : Word) (t u : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval (radix k) = w.1 ∧ f.eval 1 = w.2 ∧
    f.eval₂ (Nat.castRingHom K) t = u

abbrev WordFor (w : Word) (t u : K) := Packed 26 w t u

theorem for_atom (t : K) (i a : ℕ) : WordFor (atom i a) t ((a:K)*t^i) := by
  refine ⟨C a*X^i,?_,?_,?_⟩
  · simp [atom,radix,Nat.shiftLeft_eq,pow_mul]
  · simp [atom]
  simp

theorem Packed.plus {u v : Word} {t a b : K} (h : Packed k u t a) (g : Packed k v t b) :
    Packed k (Angle.plus u v) t (a+b) := by
  obtain ⟨f,h₁,h₂,rfl⟩ := h
  obtain ⟨g,k₁,k₂,rfl⟩ := g
  exact ⟨f+g,by rw [eval_add,h₁,k₁]; rfl,by rw [eval_add,h₂,k₂]; rfl,eval₂_add ..⟩

theorem Packed.times {u v : Word} {t a b : K} (h : Packed k u t a) (g : Packed k v t b) :
    Packed k (Angle.times u v) t (a*b) := by
  obtain ⟨f,h₁,h₂,rfl⟩ := h
  obtain ⟨g,k₁,k₂,rfl⟩ := g
  exact ⟨f*g,by rw [eval_mul,h₁,k₁]; rfl,by rw [eval_mul,h₂,k₂]; rfl,eval₂_mul ..⟩

variable [CharP K 37]

private theorem zero_value (t : K) (f : Polynomial ℕ) {n b : ℕ}
    (h : f.eval 1 < radix k) (he : f.eval (radix k) = 37*b)
    (hb : b &&& mask k n = b) : f.eval₂ (Nat.castRingHom K) t = 0 := by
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
      have := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (radix_pos k).ne')
      simp [this]
  | succ n ih =>
    obtain ⟨hl,hh⟩ := mask_drop hb
    obtain ⟨i,g,rfl⟩ := Check.Packed.split f
    rw [eval_add,eval_C,eval_mul,eval_X,one_mul] at h
    rw [eval_add,eval_C,eval_mul,eval_X] at he
    have he' : i+radix k*g.eval (radix k) = 37*(b%radix k)+radix k*(37*(b/radix k)) := by
      rw [he,add_comm (37*_),mul_left_comm,← mul_add,Nat.div_add_mod]
    have hz : i = 37*(b%radix k) := by
      have ht := congrArg (·%radix k) he'
      rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : i < radix k),Nat.mod_eq_of_lt hl] at ht
    rw [hz,add_left_cancel_iff] at he'
    have hg := Nat.eq_of_mul_eq_mul_left (radix_pos k) he'
    rw [eval₂_add,eval₂_C,eval₂_mul,ih g (by omega) hg hh,mul_zero,add_zero,hz,
      map_mul,show Nat.castRingHom K 37 = 0 from CharP.cast_eq_zero K 37,zero_mul]

theorem Packed.zero {w : Word} {t u : K} {n : ℕ} (h : Packed k w t u)
    (hd : fits k n w = true) : u = 0 := by
  obtain ⟨f,hf,h₁,rfl⟩ := h
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
  exact zero_value t f (h₁.trans_lt hd.1.1)
    (hf.trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd.1.2)).symm) hd.2

end J2.Mother26.Angle
