module

public import J2.Dense.Normalize
public import J2.Dense.Form

/-! # Validated polynomial arithmetic modulo a supplied relation -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x y z u v : K} {a b i j n w p : ℕ} {f : Polynomial ℕ}

theorem word_value (x : K) (n w : ℕ) : ∃ f : Polynomial ℕ,
    f.eval base = (word n w).code ∧ f.eval 1 = (word n w).mass ∧
    f.eval₂ (Nat.castRingHom K) x = value x n w := by
  induction n generalizing w with
  | zero => exact ⟨C w,eval_C,eval_C,eval₂_C ..⟩
  | succ n ih =>
    rw [word,value]
    split
    · exact ⟨C w,eval_C,eval_C,eval₂_C ..⟩
    obtain ⟨f,hf,hm,hv⟩ := ih (w/64)
    refine ⟨C (w%64)+X*f,?_,?_,?_⟩
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,hf]; rfl
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,hm]; rfl
    rw [eval₂_add,eval₂_C,eval₂_mul,eval₂_X,hv]
    rfl

def encode (w : ℕ) := if (word 255 w).mass ≤ budget then (word 255 w).code else limit

theorem encode_ok (x : K) (w : ℕ) : Means x (encode w) (val x w) := by
  intro hu
  unfold encode at *
  split at hu
  next h =>
    obtain ⟨f,hf,hm,hv⟩ := word_value x 255 w
    rw [ite_eq_left h]
    exact ⟨f,hf,hm.trans_le h,hv⟩
  exact False.elim (Nat.lt_irrefl _ hu)

theorem small_ok (x : K) (ha : a ≤ budget) : Means x a (a:K) :=
  fun _ => ⟨C a,eval_C,by rw [eval_C]; exact ha,eval₂_C ..⟩

theorem zero_ok (x : K) : Means x 0 0 := by
  simpa only [Nat.cast_zero] using small_ok x (Nat.zero_le _)

theorem one_ok (x : K) : Means x 1 1 := by
  simpa only [Nat.cast_one] using small_ok x (by decide : 1 ≤ budget)

/-- A reciprocal only proposes a polynomial quotient. Soundness uses the
modulus equation and the six-bit mask on the proposed digits. -/
structure Rules where
  prime : ℕ
  modulus : ℕ
  reciprocal : ℕ
  offset : ℕ

namespace Rules
variable {r : Rules}

structure Valid (r : Rules) (x : K) : Prop where
  low : 1 < r.prime
  high : r.prime ≤ 64
  eqn : Means x r.modulus 0

def correction (r : Rules) (w : ℕ) :=
  (normalize r.prime (3*capacity)
    (normalize r.prime (2*capacity) w*r.reciprocal) >>> r.offset) &&& cut capacity 6

def plus (r : Rules) (a b : ℕ) :=
  if a < limit ∧ b < limit then normalize r.prime (2*capacity) (a+b) else limit

def prod (r : Rules) (a b : ℕ) :=
  if a = 0 ∨ b = 0 then 0 else
  if a < limit ∧ b < limit ∧ r.modulus < limit then
    normalize r.prime (2*capacity) (a*b+r.modulus*r.correction (a*b))
  else limit

variable [CharP K r.prime] (h : r.Valid x)
include h

theorem plus_ok (ha : Means x a u) (hb : Means x b v) : Means x (r.plus a b) (u+v) := by
  rw [plus]
  split
  next hh =>
    obtain ⟨f,hf,mf,vf⟩ := ha hh.1
    obtain ⟨g,hg,mg,vg⟩ := hb hh.2
    apply normalized_means (f := f+g) h.low h.high
    · rw [Polynomial.eval_add]
      exact (Nat.add_le_add mf mg).trans_lt (by decide)
    · rw [Polynomial.eval_add,hf,hg]
    rw [eval₂_add,vf,vg]
  exact fun ht => False.elim (Nat.lt_irrefl _ ht)

theorem prod_ok (ha : Means x a u) (hb : Means x b v) : Means x (r.prod a b) (u*v) := by
  rw [prod]
  split
  next hh =>
    rcases hh with rfl|rfl
    · rw [ha.zero,zero_mul]; exact zero_ok _
    rw [hb.zero,mul_zero]; exact zero_ok _
  split
  next hh =>
    obtain ⟨f,hf,mf,vf⟩ := ha hh.1
    obtain ⟨g,hg,mg,vg⟩ := hb hh.2.1
    obtain ⟨M,hM,mM,vM⟩ := h.eqn hh.2.2
    obtain ⟨q,hq,mq⟩ : ∃ q : Polynomial ℕ, q.eval base = r.correction (a*b) ∧
        q.eval 1 ≤ budget := small_cut _ _
    apply normalized_means (f := f*g+M*q) h.low h.high
    · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul]
      exact (Nat.add_le_add (Nat.mul_le_mul mf mg) (Nat.mul_le_mul mM mq)).trans_lt (by decide)
    · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hf,hg,hM,hq]
    rw [eval₂_add,eval₂_mul,eval₂_mul,vf,vg,vM,zero_mul,add_zero]
  exact fun ht => False.elim (Nat.lt_irrefl _ ht)

end Rules

end J2.Dense
