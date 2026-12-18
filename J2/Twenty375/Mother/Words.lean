module

public import J2.Twenty375.Mother.Resultant

/-! # Verifying the residue computations in the degree-twenty quotient -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Check

namespace Mother

variable {K : Type*} [Field K] {F S M : K[X]} {a b c d p q r x : K} {i j : ℕ}

open Check.Packed

def word : List ℤ → Word
  | [] => lit 0
  | i::l => plus (lit (i%53).toNat) (prod indet (word l))

def wordPow (a : Word) : ℕ → Word
  | 0 => lit 1
  | n+1 => prod (wordPow a n) a

def wordSub (a b : Word) := plus a (prod (neg 53) b)

def code := byte 32

def matchesWord (a b : Word) (q : ℕ) :=
  check 53 (plus (wordSub a b) (prod (code q) (word constraint)))

def record (a : Word) (k q : ℕ) := matchesWord a (code k) q

def certifyInverse (a : Word) (k q : ℕ) := matchesWord (prod a (code k)) (lit 1) q

variable {u v : K} {s t : Word} [CharP K 53]

theorem read (r : K) (l : List ℤ) : Encodes r (word l) (Horner.val r l) := by
  induction l with
  | nil => exact word_zero _
  | cons a l ih =>
    rw [word,Horner.val,← char_cast (by decide : 0 < 53) a]
    exact (constant _ _).add ((variable_word _).mul ih)

theorem subtract (hs : Encodes r s u) (ht : Encodes r t v) :
    Encodes r (wordSub s t) (u-v) := by
  rw [sub_eq_add_neg,← neg_one_mul]
  exact hs.add ((neg_ok (by decide) _).mul ht)

omit [CharP K 53] in
theorem power (hs : Encodes r s u) (n : ℕ) : Encodes r (wordPow s n) (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact word_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem equal (h : Horner.val r constraint = 0) (hs : Encodes r s u)
    (ht : Encodes r t v) (q : ℕ) (he : matchesWord s t q = true) : u = v := by
  have hz := read r constraint
  rw [h] at hz
  obtain ⟨_,hq⟩ := byte_ok r 32 q
  have hv := ((subtract hs ht).add (hq.mul hz)).zero he
  simpa [sub_eq_zero] using hv

theorem reduceCode (h : Horner.val r constraint = 0) (hs : Encodes r s u)
    (k q : ℕ) (he : record s k q = true) : Encodes r (code k) u := by
  obtain ⟨_,hk⟩ := byte_ok r 32 k
  rw [equal h hs hk q he]
  exact hk

theorem invert (h : Horner.val r constraint = 0) (hs : Encodes r s u)
    (k q : ℕ) (he : certifyInverse s k q = true) : u ≠ 0 ∧ Encodes r (code k) u⁻¹ := by
  obtain ⟨_,hk⟩ := byte_ok r 32 k
  have hx := equal h (hs.mul hk) (word_one _) q he
  exact ⟨left_ne_zero_of_mul (hx.trans_ne one_ne_zero),inv_eq_of_mul_eq_one_right hx ▸ hk⟩

end Mother

end J2.Twenty375
