module

public import J2.ThreeNinetyOne.FourSplit
public import J2.MomentOrder.Column
public import J2.MomentOrder.Group
public import J2.Path.Apply

/-! # Six vanishing moments at the quadruple roots of the threefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track12 (g : Routed P Q H z 2 3 104 26 104 26 13 3 26 10 4 ⟨104,13,[]⟩) : False := by
  obtain ⟨U,V,R,f,J,t⟩ := full_class g.toBranch (γ := 16) rfl rfl (l := 2)
    (by decide) (by decide) (by decide +kernel)
  have hv : Value U (y K^0*V) 8 256 33 0 := by
    apply t.value _ (by decide)
    refine quiet t.table (by decide) (by decide) t.source (by decide)
      (E' := 780) rfl (F' := 1170) rfl (by decide) (by decide) ?_
    intro j hj
    have hc : (group f 4).card ≤ 6 := by have := t.count; omega
    refine sparse_heavy t.first t.monic.ne_zero (by decide) t.source.single hc t.masses
      (w := j-32) (by omega) (by omega) (by decide) (by omega) ?_
    intro z hz q v hq hv
    obtain ⟨_,_,_,_,h⟩ := Four.resolve (t.chart hz (by decide))
    exact h.early (by omega) (by omega) hv
  obtain ⟨_,_,_,_,h⟩ := Four.resolve (t.at_zero t.root (by decide))
  exact h.signal (by simpa using hv)

end J2.ThreeNinetyOne
