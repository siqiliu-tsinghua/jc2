module

public import J2.ThreeTwentyNine.Eight
public import J2.SixFive.Split

/-! # The index-21 residue at the integral sixfold split -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

open MomentOrder

theorem thirtySecond (g : Routed P Q H z 2 3 90 18 90 18 6 1 18 5 6 ⟨90,18,[]⟩) : False := by
  obtain ⟨U,V,R,f,J,t,hn⟩ := full_index g.toBranch (γ := 7) rfl rfl (l := 3)
    (by decide) (by decide) (by decide +kernel) (i := 3) (by decide +kernel)
  have hv : Value U (y K^0*V) 12 256 21 0 := by
    apply t.value _ (by decide)
    refine quiet t.table (by decide) (by decide) t.source (by decide)
      (E' := 216) rfl (F' := 324) rfl (by decide) (by decide) ?_
    intro j hj
    have hc : (group f 6).card ≤ 2 := by have := t.count; omega
    refine sparse_heavy t.first t.monic.ne_zero (by decide) t.source.single hc t.masses
      (w := j-20) (by omega) (by omega) (by decide) (by omega) ?_
    intro z hz q v hq hv
    obtain ⟨_,_,h⟩ := SixFive.resolve (t.chart hz (by decide))
      (TwinFives.centered_parent hn t.table.monic.border_ne z)
    exact h.early (by omega) (by omega) hv
  obtain ⟨_,_,h⟩ := SixFive.resolve (t.at_zero t.root (by decide)) hn
  exact h.signal (by simpa using hv)

end J2.ThreeTwentyNine
