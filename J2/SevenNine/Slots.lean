module

public import J2.SevenNine.Shear
public import J2.Check.Labels

/-! # Prime labels for the midpoint coefficients and the six source parameters -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Check

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable {σ : ℕ → K}

def p (i j : ℕ) := label (10*i+j)
def q (i j : ℕ) := label (50+10*i+j)
def t (i : ℕ) := label (100+i)
def source := label 106

def small : Table := fun i j =>
  if 7 < 2*i+j then (1,0) else if i = 0 ∧ j = 7 then (1,1) else (p i j,1)

def large : Table := fun i j =>
  if 9 < 2*i+j then (1,0) else if i = 0 ∧ j = 9 then (1,1) else (q i j,1)

def slots (P Q : Plane K) (u : Polynomial K) (J : K) (a : ℕ) :=
  if a < 50 then entry P (a/10) (a%10)
  else if a < 100 then entry Q ((a-50)/10) (a%10)
  else if a < 106 then u.coeff (a-100)
  else J/2

def assign (P Q : Plane K) (u : Polynomial K) (J : K) (a : ℕ) :=
  slots P Q u J (decode a)

theorem read_p (hi : i < 5) (hj : j < 10) :
    value (assign P Q u J) (p i j) = entry P i j := by
  unfold assign p
  rw [value_label _ (by omega),slots,ite_eq_left (by omega),
    show (10*i+j)/10 = i by omega,show (10*i+j)%10 = j by omega]

theorem read_q (hi : i < 5) (hj : j < 10) :
    value (assign P Q u J) (q i j) = entry Q i j := by
  unfold assign q
  rw [value_label _ (by omega),slots,ite_eq_right (by omega),ite_eq_left (by omega),
    show (50+10*i+j-50)/10 = i by omega,show (50+10*i+j)%10 = j by omega]

theorem read_t (hi : i ≤ 5) : value (assign P Q u J) (t i) = u.coeff i := by
  unfold assign t
  rw [value_label _ (by omega),slots,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show 100+i-100 = i by omega]

theorem read_src : value (assign P Q u J) source = J/2 := by
  unfold assign source
  rw [value_label _ (by decide)]
  rfl

theorem Ready.small (h : Ready P Q u J) : Represents (assign P Q u J) small P := by
  intro i j
  unfold SevenNine.small
  split
  · rename_i he
    simp [outside (n := 7) h.ph he]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [value_one,h.pm]
  simp [read_p (i := i) (j := j) (by omega) (by omega)]

theorem Ready.large (h : Ready P Q u J) : Represents (assign P Q u J) large Q := by
  intro i j
  unfold SevenNine.large
  split
  · rename_i he
    simp [outside (n := 9) h.qh he]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [value_one,h.qm]
  simp [read_q (i := i) (j := j) (by omega) (by omega)]

end J2.SevenNine
