module

public import J2.Check.Lanes.Tagged

/-! # Checking individual powers by interval sums -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes.Tagged

variable {K : Type*} [Field K] {σ : ℕ → K} {i j m k n p : ℕ} {s : Blocks}

/-- Pack the target all the way up to its actual exponent. The generic
row reader has a fixed fuel budget for each sparse monomial. -/
def addPower (p i j m k : ℕ) (s : Blocks) : Blocks :=
  (0,collect i j k (m^k) (.lit ((1:ℤ) % (p:ℤ)).toNat))::s

theorem Total.power_zero [CharP K p] (h : Total σ (value σ i) (value σ j) s 0)
    (hp : 0 < p) (hq : p ≤ 256)
    (hc : Covered p (addPower p i j m k s) n)
    (he : bounded n (addPower p i j m k s) = true) : value σ m = 0 := by
  have ht := collect_ok (σ := σ)
    (Cell.lit_ok (value σ i) (value σ j) ((1:ℤ) % (p:ℤ)).toNat) k (m^k)
  have hv := (Total.cons ht h).zero hq hc he
  rw [Packed.char_cast hp,Int.cast_one,mul_one,add_zero,Check.value_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

end J2.Check.Lanes.Tagged
