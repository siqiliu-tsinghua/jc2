module

public import J2.Check.Lanes.Power

/-! # Power membership with a sparse polynomial target -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

def power : ℕ → Expr → Expr
  | 0, _ => [(1,.lit 1)]
  | n+1, f => mul f (power n f)

def consequence (p x y : ℕ) (fs : List Check.Sum) (f : Check.Sum) (k : ℕ)
    (cs : List Codes) : Bool :=
  vanish p (merge (power k (gather p x y f)) (linear p x y fs cs))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y k : ℕ} {s : Expr} {u a b : K}
    {fs : List Check.Sum} {f : Check.Sum} {cs : List Codes}

theorem Means.pow (h : Means σ a b s u) (k : ℕ) : Means σ a b (power k s) (u^k) := by
  induction k with
  | zero => simpa [power] using Means.atom (σ := σ) (Cell.lit_ok a b 1)
  | succ k ih => rw [power,pow_succ']; exact h.prod ih

theorem consequence_ok [CharP K p] (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 64)
    (he : consequence p x y fs f k cs = true) : Check.eval σ f = 0 := by
  have hh := (((gather_ok σ hp x y f).pow k).add (linear_zero hp x y h cs)).zero hq he
  exact eq_zero_of_pow_eq_zero (by rwa [add_zero] at hh : Check.eval σ f^k = 0)

end J2.Check.Lanes
