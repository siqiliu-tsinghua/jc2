module

public import J2.TwoFifty.Fifth.Lift
public import J2.Approx.Overlap

/-! # Missing terms below the fourth row of the common root -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q S : Plane K}
    {J z : K} {n i j u : ℕ}

theorem Pair.gap (h : Pair P Q z J) (hq : Level (dir 1 2) Q 50)
    (hh : ¬∃ b, PureRow (dir 1 2) Q 50 b) (hn : 0 < n) (he : 2 ∣ n)
    (hs : border S = X^(4*n+4)*(X+C z)^n) (hl : Level (dir 1 2) S (5*n+4))
    (hd : x K^(precision n) ∣ y K^40*Q^n-S^10)
    (hi : i < precision n) (hu : u < 5*n+2) (hj : j < 4)
    (ht : i+u+j*2 = (5*n+4)*2) : entry S i j = 0 := by
  obtain ⟨T,hm,hT,hv⟩ := h.backward hq hh hn he
  refine Approx.reverse_gap (e := 10) (by decide) hq hm hT hv
    (Approx.monic_level hl (by decide) ?_ ?_) hl hd hi hu hj ht
  · rw [hs]
    exact (monic_X_pow _).mul ((monic_X_add_C _).pow _)
  rw [hs,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero _))]
  simp; omega

end J2.TwoFifty.Fifth
