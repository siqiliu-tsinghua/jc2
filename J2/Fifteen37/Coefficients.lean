module

public import J2.Fifteen37.Shape
public import J2.Check.Series
public import J2.Check.Modular

/-! # The two homogeneous minors of the eighth through eleventh coefficients -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Check

variable {K : Type*} [Field K] {f g l u : K[X]} {a b t J : K}
    {i j k n : ℕ}
local notation "L" => Good.linear

def fast (n i : ℕ) : ℕ :=
  if i ≤ n then n.factorial / (i.factorial * (n-i).factorial) else 0

theorem fast_eq (n i : ℕ) : fast n i = n.choose i := by
  unfold fast
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def bin (p n : ℕ) : Series := fun i => if i ≤ n then [(p^i,fast n i)] else []
def row (m n : ℕ) := (bin 2 m).prod (bin 3 n)
def det (m n i : ℕ) := minus (mul (row m n i) (row m n (i+2)))
  (mul (row m n (i+1)) (row m n (i+1)))

def minor {R : Type*} [CommRing R] (S : R[X]) (i : ℕ) :=
  S.coeff i*S.coeff (i+2)-S.coeff (i+1)*S.coeff (i+1)

def test (a b : K) (i : ℕ) := if i = 2 then a else b

theorem bin_read {p : ℕ} (σ : ℕ → K) (n : ℕ) (hp : Nat.Prime p) :
    ModelsCoeffs σ (bin p n) (L (σ p)^n) := by
  intro j
  rw [ElevenFive.coeff_linear,bin]
  split
  · simp [Check.eval,fast_eq,value_pow,value_prime _ hp]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  rfl

theorem row_read (a b : K) (m n : ℕ) :
    ModelsCoeffs (test a b) (row m n) (L a^m*L b^n) :=
  (bin_read _ _ (by decide : Nat.Prime 2)).prod (bin_read _ _ (by decide : Nat.Prime 3))

theorem det_read (a b : K) (m n i : ℕ) : Check.eval (test a b) (det m n i) =
    minor (L a^m*L b^n) i := by
  rw [det,eval_minus,Check.eval_mul,Check.eval_mul,row_read,row_read,row_read,minor]

def constraint (n : ℕ) :=
  if n = 1 then minus (row 23 32 37) [(3^37,1)] else row 23 16 37

def system (n i : ℕ) := [constraint n,det 25 n i]

theorem solutions (ha : (L a^23*L b^32).coeff 37 = b^37)
    (hz : minor (L a^25*L b) i = 0) : Zeroes (test a b) (system 1 i) := by
  intro q hq
  rcases (show q = constraint 1 ∨ q = det 25 1 i by simpa [system] using hq) with rfl|rfl
  · rw [constraint,ite_eq_left rfl,eval_minus,row_read,ha,Check.eval,value_pow,
      value_prime _ (by decide : Nat.Prime 3)]
    simp [test,Check.eval]
  rw [det_read,pow_one,hz]

theorem solutions' (ha : (L a^23*L b^16).coeff 37 = 0)
    (hz : minor (L a^25*L b^19) i = 0) : Zeroes (test a b) (system 19 i) := by
  intro q hq
  rcases (show q = constraint 19 ∨ q = det 25 19 i by simpa [system] using hq) with rfl|rfl
  · rw [constraint,ite_eq_right (by decide : 19 ≠ (1:ℕ)),row_read,ha]
  rw [det_read,hz]

end J2.Fifteen37
