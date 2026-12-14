module

public import J2.Check.PackedRow

/-! # Packed repeated squaring and Bézout witnesses for Frobenius powers -/

@[expose] public section
noncomputable section
namespace J2.Check.Packed

variable {K : Type*} [Field K] {x u : K} {p n : ℕ} {f : Word}

/-- Input literals use one byte per coefficient. -/
def byte : ℕ → ℕ → Word
  | 0, _ => lit 0
  | n+1, i => if i == 0 then lit 0
    else plus (lit (i%256)) (prod indet (byte n (i/256)))

theorem byte_ok (x : K) (d i : ℕ) : ∃ y, Encodes x (byte d i) y := by
  induction d generalizing i with
  | zero => exact ⟨0,word_zero _⟩
  | succ d ih =>
    rw [byte]
    split
    · exact ⟨0,word_zero _⟩
    obtain ⟨_,h⟩ := ih (i/256)
    exact ⟨_,(constant x _).add ((variable_word x).mul h)⟩

def monicWord (p : ℕ) : List ℤ → Word
  | [] => lit 1
  | i::l => plus (lit (i%p).toNat) (prod indet (monicWord p l))

def monicVal {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 1
  | i::l => i+x*monicVal x l

def neg (p : ℕ) := lit ((-1:ℤ)%p).toNat

def squareBit (n : ℕ) (a : Word) := prod (prod a a) (if n%2 == 0 then lit 1 else indet)

abbrev HalfPowers := List (ℕ × ℕ)

def powers (p : ℕ) (f : Word) : ℕ → Word → HalfPowers → Bool
  | n,r,[] => n == 1 && check p (plus r (prod (neg p) indet))
  | n,r,(s,q)::cs =>
    check p (plus (squareBit n (byte 32 s)) (plus (prod (neg p) r) (prod (byte 32 q) f))) &&
      powers p f (n/2) (byte 32 s) cs

def testFixed (p n : ℕ) (f : Word) (r a b : ℕ) (cs : HalfPowers) :=
  powers p f (p^n) (byte 32 r) cs &&
  check p (plus (plus (prod (byte 32 a) (plus (byte 32 r) (prod (neg p) indet)))
    (prod (byte 32 b) f)) (neg p))

variable [CharP K p] {cs : HalfPowers} {r : Word}

theorem monic_ok (hp : 0 < p) (x : K) (l : List ℤ) :
    Encodes x (monicWord p l) (monicVal x l) := by
  induction l with
  | nil => exact word_one _
  | cons a l ih =>
    rw [monicVal,monicWord,← char_cast hp a]
    exact (constant x _).add ((variable_word x).mul ih)

theorem neg_ok (hp : 0 < p) (x : K) : Encodes x (neg p) (-1) := by
  have h := constant x ((-1:ℤ)%p).toNat
  rw [char_cast hp,Int.cast_neg,Int.cast_one] at h
  exact h

omit [CharP K p] in
theorem square_ok (h : Encodes x r (x^(n/2))) :
    Encodes x (squareBit n r) (x^n) := by
  have ht : Encodes x (if n%2 == 0 then lit 1 else indet) (x^(n%2)) := by
    split
    · rename_i he; rw [beq_iff_eq] at he; rw [he,pow_zero]; exact word_one _
    · rename_i he; rw [beq_iff_eq] at he
      rw [show n%2 = 1 by omega,pow_one]; exact variable_word _
  simpa only [squareBit,← pow_add,← two_mul,Nat.div_add_mod] using (h.mul h).mul ht

theorem powers_ok (hp : 0 < p) (hf : Encodes x f 0) (hu : Encodes x r u)
    (he : powers p f n r cs = true) : u = x^n := by
  induction cs generalizing n r u with
  | nil =>
    rw [powers,Bool.and_eq_true,beq_iff_eq] at he
    have hz := (hu.add ((neg_ok hp x).mul (variable_word _))).zero he.2
    rw [he.1,pow_one]
    simpa [sub_eq_add_neg,← sub_eq_zero] using hz
  | cons t cs ih =>
    obtain ⟨s,q⟩ := t
    rw [powers,Bool.and_eq_true] at he
    obtain ⟨v,hv⟩ := byte_ok x 32 s
    obtain ⟨_,hq⟩ := byte_ok x 32 q
    rw [ih hv he.2] at hv
    have hz := ((square_ok hv).add (((neg_ok hp x).mul hu).add (hq.mul hf))).zero he.1
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz : x^n-u = 0)).symm

theorem not_fixed {a b c : ℕ} (hp : 0 < p) (hf : Encodes x f 0)
    (he : testFixed p n f a b c cs = true) : x^(p^n) ≠ x := by
  intro h
  rw [testFixed,Bool.and_eq_true] at he
  obtain ⟨_,hr⟩ := byte_ok x 32 a
  obtain ⟨_,ha⟩ := byte_ok x 32 b
  obtain ⟨_,hb⟩ := byte_ok x 32 c
  rw [powers_ok hp hf hr he.1,h] at hr
  have hz := (((ha.mul (hr.add ((neg_ok hp x).mul (variable_word _)))).add
    (hb.mul hf)).add (neg_ok hp x)).zero he.2
  simp at hz

end J2.Check.Packed
