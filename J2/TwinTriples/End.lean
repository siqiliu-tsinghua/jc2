module

public import J2.TwinTriples.Triple
public import J2.MomentOrder.Column

/-! # Exclude four sixfold centers by eight polynomial tests at index thirteen -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}

open MomentOrder

theorem column (t : FullClass 2 3 10 3 30 7 6 3 P Q R f J) :
    Value P (y K*Q) 12 256 13 0 := by
  rw [← pow_one (y K)]
  apply t.value _ (by decide)
  refine quiet t.table (by decide) (by decide) t.source (by decide)
    (E' := 400) rfl (F' := 600) rfl (by decide) (by decide) ?_
  intro i hi
  have hc : (group f 6).card ≤ 4 := by have := t.count; omega
  refine sparse_heavy t.first t.monic.ne_zero (by decide) t.source.single hc t.masses
    (w := i-11) (by omega) (by omega) (by decide) (by omega) ?_
  intro z hz q v hq hv
  exact delay (t.chart hz (by decide)) hi (by omega) hv

theorem impossible (h : Branch P Q H z 100 2 3 70 30 5 2 10 3 6) : False := by
  obtain ⟨U,V,R,f,J,t⟩ := full_class h (γ := 7) rfl rfl (l := 3)
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨a,H,L,g⟩ := pair (t.at_zero t.root (by decide))
  exact g.signal (column (t.shear (by decide : 0 < 1) (by decide) a))

end J2.TwinTriples
