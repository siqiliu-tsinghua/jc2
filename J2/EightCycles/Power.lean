module

public import J2.Check.PackedFrobenius

/-! # Checking powers of arbitrary polynomials at a root in finite characteristic -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Check.Packed

variable {K : Type*} [Field K] {t x y c : K}
    {p d : ℕ} {f r a b : Word}

abbrev Row := List ℕ

def word : Row → Word
  | [] => lit 0
  | i::l => plus (lit i) (prod indet (word l))

def atPoint (t : K) : Row → K
  | [] => 0
  | i::l => i+t*atPoint t l

theorem at_ok (t : K) (l : Row) : Encodes t (word l) (atPoint t l) := by
  induction l with
  | nil => exact word_zero _
  | cons i l ih => exact (constant _ _).add ((variable_word _).mul ih)

/-- The supplied multiple of the modulus cancels the difference. -/
def equal (p : ℕ) (f a b : Word) (q : Row) :=
  check p (plus a (plus (prod (neg p) b) (prod (word q) f)))

def step (n : ℕ) (a r : Word) :=
  prod (prod r r) (if n%2 == 0 then lit 1 else a)

def raised (p : ℕ) (f a : Word) : ℕ → Word → List (Row × Row) → Bool
  | n,r,[] => n == 1 && equal p f r a []
  | n,r,(s,q)::tail =>
    equal p f (step n a (word s)) r q && raised p f a (n/2) (word s) tail

theorem step_ok (ha : Encodes t a x) (hr : Encodes t r (x^(d/2))) :
    Encodes t (step d a r) (x^d) := by
  have ht : Encodes t (if d%2 == 0 then lit 1 else a) (x^(d%2)) := by
    split
    · rename_i he; rw [beq_iff_eq] at he; rw [he,pow_zero]; exact word_one _
    · rename_i he; rw [beq_iff_eq] at he; rw [show d%2 = 1 by omega,pow_one]; exact ha
  simpa only [step,← pow_add,← two_mul,Nat.div_add_mod] using (hr.mul hr).mul ht

variable [CharP K p]

theorem equal_ok {q : Row} (hp : 0 < p) (hf : Encodes t f 0)
    (ha : Encodes t a x) (hb : Encodes t b y)
    (he : equal p f a b q = true) : x = y := by
  have hz := (ha.add (((neg_ok hp t).mul hb).add ((at_ok t q).mul hf))).zero he
  simpa [sub_eq_add_neg,← sub_eq_zero] using hz

theorem raised_ok {cs : List (Row × Row)} (hp : 0 < p) (hf : Encodes t f 0)
    (ha : Encodes t a x) (hr : Encodes t r y)
    (he : raised p f a d r cs = true) : y = x^d := by
  induction cs generalizing d y r with
  | nil =>
    rw [raised,Bool.and_eq_true,beq_iff_eq] at he
    rw [he.1,pow_one]
    exact equal_ok hp hf hr ha he.2
  | cons t' cs ih =>
    obtain ⟨s,q⟩ := t'
    rw [raised,Bool.and_eq_true] at he
    have hs := at_ok t s
    rw [ih hs he.2] at hs
    exact (equal_ok hp hf (step_ok ha hs) hr he.1).symm

end J2.EightCycles
