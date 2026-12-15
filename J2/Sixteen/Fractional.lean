module

public import J2.Sixteen.Test
public import J2.MomentOrder.Stable

/-! # Lowering the outer degree while preserving either fractional split -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

structure OnSlope (P Q H : Plane K) (m d e : ℕ) : Prop where
  tie : Tie P Q 2 3 16 6 m
  cut : Cut 2 3 20 4 16 6 m d e
  split : Split P Q H 2 3 16 6 m

omit [CharZero K] [IsAlgClosed K] in
theorem OnSlope.shear (g : OnSlope P Q H m d e) (hm : 3 < m) (hi : 1 < i) (u : K) :
    OnSlope (subst (x K) (shiftY i u) P) (subst (x K) (shiftY i u) Q) H m d e := by
  have hx : 6 < i*m := lt_of_lt_of_le (by omega : 6 < 2*m) (Nat.mul_le_mul_right _ hi)
  exact ⟨g.tie.late_shift hx u,g.cut,g.split.late_shift g.tie hx u⟩

theorem Column.lower (h : Column P Q R f J b) (g : OnSlope P Q H m d e) (hm : 3 < m)
    (hne : entry R 21 39 ≠ 0) :
    ∃ U V T : Plane K, Column U V T f J b ∧ OnSlope U V H m d e ∧ Level (dir 1 1) U 40 := by
  let A (U V : Plane K) := ∃ T, Column U V T f J b ∧ OnSlope U V H m d e
  obtain ⟨U,V,⟨T,t,hg⟩,hu⟩ := h.table.equality_lower (by decide) h.source (by decide)
    (G := 200) (H := 300) rfl rfl (by decide) hne (d := 105) rfl (by decide)
    (l := 1) rfl A ⟨R,h,g⟩ (by
      rintro U V i z hi hi' ⟨T,t,hg⟩
      exact ⟨_,t.shear (by omega) hi' z,hg.shear hm hi z⟩)
    (k := 6) (by decide) (by decide) h.table.first
  exact ⟨U,V,T,t,hg,hu⟩

omit [IsAlgClosed K] in
theorem Column.child (h : Column P Q R f J b) (g : OnSlope P Q H m d e) :
    ∃ α β J' : K, α ≠ 0 ∧ β ≠ 0 ∧ Face 2 3 d e 16
      (MvPolynomial.C α*focus 6 m 32 P) (MvPolynomial.C β*focus 6 m 48 Q)
      (GD.unitLeading (col H)) J' :=
  normalized_child (h.at_zero h.root (by decide)) g.tie g.cut g.split

end J2.Sixteen
