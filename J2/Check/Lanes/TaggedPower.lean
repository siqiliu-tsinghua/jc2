module

public import J2.Check.Lanes.Tagged

/-! # Checking individual powers by interval sums -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes.Tagged

variable {K : Type*} [Field K] {σ : ℕ → K} {i j m k n p : ℕ} {s : Blocks}

def addPower (p i j m k : ℕ) (s : Blocks) : Blocks :=
  (0,gather p i j [(m^k,1)])::s

theorem Total.power_zero [CharP K p] (h : Total σ (value σ i) (value σ j) s 0)
    (hp : 0 < p) (hq : p ≤ 256)
    (hc : Covered p (addPower p i j m k s) n)
    (he : bounded n (addPower p i j m k s) = true) : value σ m = 0 := by
  have hv := (Total.cons (gather_ok σ hp i j [(m^k,1)]) h).zero hq hc he
  simp only [Check.eval,Int.cast_one,one_mul,add_zero,Check.value_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

end J2.Check.Lanes.Tagged
