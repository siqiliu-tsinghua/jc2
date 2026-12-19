module

public import J2.ThreeEightyFour.TwelveHermite
import J2.ThreeEightyFour.TwelveFinish

/-! # Only three triple points can remain in the integral twelvefold branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

theorem Column.three (h : Column P Q f J) (ha : Attached P Q) :
    (group f 3).card = 3 := by
  refine h.many.resolve_right fun hc => ?_
  obtain ⟨u,hu,D,R,hf⟩ := h.special ha hc
  exact Finite.exclude hu hf

end J2.ThreeEightyFour.Twelve
