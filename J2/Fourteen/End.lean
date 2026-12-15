module

public import J2.SixOrigin.End
public import J2.FourteenA.Root
public import J2.FourteenB.End
public import J2.FourteenC.End

/-! # Exhaustion of the three families of the fourteenfold angle -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : Polynomial K} {J z : K}

theorem Regular.exclude (h : Regular P Q f J) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 5)
  obtain ⟨s⟩ := h.setup O
  cases s.mark with
  | first t _ hf =>
    by_cases ht : t = 0
    · subst t
      exact SixOrigin.zero s hf
    exact FourteenA.nonzero s hf ht
  | second t ht hf => exact FourteenB.exclude s ht hf
  | third t ht hf => exact FourteenC.exclude s ht hf

theorem second (h : Branch P Q H z 57 4 5 42 15 3 1 3 2 14) : False := by
  obtain ⟨_,_,_,_,hc⟩ := input h (third K)
  exact hc.exclude

end J2.Fourteen
