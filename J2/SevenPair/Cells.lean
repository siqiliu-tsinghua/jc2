module

public import J2.SevenPair.Reduction

/-! # The two angular parameters in the byte-packed Bézout system -/

@[expose] public section
noncomputable section
namespace J2.SevenPair.Reduction
open Check Check.Lanes Angle

variable {K : Type*} [Field K] [CharP K 71] {X Y u : K} {a : Cell} {σ : ℕ → K}

def first : Expr := [(1,phiAt .fst)]
def second : Expr := [(1,phiAt .snd)]
def leading : Expr := [(1,sourceAt .fst)]

def term (i : ℕ) (k : ℤ) (c : Cell) : Item :=
  (2^i, (Cell.lit (k%71).toNat).prod c)

def shared : Expr :=
  [term 0 1 (sourceAt .fst),term 11 (-(8^8)) (sourceAt .snd)]

def total : Expr :=
  [term 0 1 (sixAt .fst),term 3 (8^2) (sixAt .snd)]

def multiplier (a b : Cell) := ((driftAt a).prod (driftAt a)).prod (variationAt b)

def response : Expr :=
  [term 0 (8-4) ((multiplier .fst .snd).prod (ampAt .fst)),
   term 1 (2*8) ((multiplier .snd .fst).prod (ampAt .fst)),
   term 2 (2*8) ((multiplier .fst .snd).prod (ampAt .snd)),
   term 3 (-((4*8-1)*8)) ((multiplier .snd .fst).prod (ampAt .snd))]

theorem first_ok (σ : ℕ → K) (X Y : K) : Means σ X Y first (Horner.val X phi) :=
  Means.atom (phi_ok (Cell.fst_ok X Y))

theorem second_ok (σ : ℕ → K) (X Y : K) : Means σ X Y second (Horner.val Y phi) :=
  Means.atom (phi_ok (Cell.snd_ok X Y))

theorem leading_ok (σ : ℕ → K) (X Y : K) : Means σ X Y leading (source X) :=
  Means.atom (source_ok (Cell.fst_ok X Y))

theorem term_ok {v : K} (i : ℕ) (k : ℤ) (h : a.Encodes X Y u) {s : Expr}
    (hs : Means σ X Y s v) : Means σ X Y (term i k a::s) ((σ 2)^i*(k*u)+v) := by
  have hh := (Cell.lit_ok X Y (k%71).toNat).mul h
  rw [show ((↑(k%71).toNat):K) = k from Packed.char_cast (by decide : 0 < 71) k] at hh
  have ht := Means.cons (m := 2^i) hh hs
  rw [value_pow,value_prime _ (by decide : Nat.Prime 2)] at ht
  exact ht

theorem shared_ok (σ : ℕ → K) (X Y : K) (hs : sameSource X Y 8 (σ 2)) :
    Means σ X Y shared 0 := by
  have ht := term_ok (σ := σ) 0 1 (source_ok (Cell.fst_ok X Y))
    (term_ok 11 (-(8^8)) (source_ok (Cell.snd_ok X Y)) .nil)
  push_cast at ht
  unfold sameSource at hs
  convert ht using 1 <;> try rfl
  linear_combination -hs

theorem total_ok (σ : ℕ → K) (X Y : K) :
    Means σ X Y total (pole X Y 8 (σ 2)) := by
  have ht := term_ok (σ := σ) 0 1 (six_ok (Cell.fst_ok X Y))
    (term_ok 3 (8^2) (six_ok (Cell.snd_ok X Y)) .nil)
  push_cast at ht
  convert ht using 1 <;> try rfl
  unfold pole
  ring

theorem multiplier_ok {b : Cell} {v : K} (h : a.Encodes X Y u) (g : b.Encodes X Y v) :
    (multiplier a b).Encodes X Y (drift u^2*variation v) := by
  rw [pow_two]
  exact ((drift_ok h).mul (drift_ok h)).mul (variation_ok g)

theorem response_ok (σ : ℕ → K) (X Y : K) :
    Means σ X Y response (cubic X Y 8 (σ 2)) := by
  have ha := Cell.fst_ok X Y
  have hb := Cell.snd_ok X Y
  have hl := multiplier_ok ha hb
  have hr := multiplier_ok hb ha
  have ht := term_ok (σ := σ) 0 (8-4) (hl.mul (amp_ok ha))
    (term_ok 1 (2*8) (hr.mul (amp_ok ha))
    (term_ok 2 (2*8) (hl.mul (amp_ok hb))
    (term_ok 3 (-((4*8-1)*8)) (hr.mul (amp_ok hb)) .nil)))
  push_cast at ht
  convert ht using 1 <;> try rfl
  unfold cubic
  ring

end J2.SevenPair.Reduction
