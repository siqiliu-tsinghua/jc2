module

public import J2.PowerTrace.Budget
public import J2.TwoThirtyOne.Single
public import J2.Path.Apply

/-! # Two fourth-order roots and an isolated fifth-order root at height twelve -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {R : Plane K} {f : K[X]} {J : K}

open scoped Classical

theorem quartic_pair (h : FullClass 2 7 3 2 12 4 4 1 P Q R f J) : False := by
  have hc : (group f 4).card ≤ 2 := by have := h.count; omega
  have hv := h.ratio (p := 3) (q := 1) (i := 5) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 90) rfl (F := 315) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 5 7) rfl (d := 1) rfl (by decide)
    (w := 2) rfl (by decide)
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 1)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

theorem ninth (g : Routed P Q H z 2 7 33 12 33 12 3 1 3 2 4 ⟨33,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  exact quartic_pair h

theorem quintic_single (h : FullClass 3 7 3 2 12 4 5 1 P Q R f J)
    (hc : (group f 5).card ≤ 1) : False := by
  have hv := h.ratio (p := 2) (q := 1) (i := 4) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 135) rfl (F := 315) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  apply TwoThirtyOne.fifth_test h.toFace h.root
  simpa only [pow_one] using h.ratio_value hv (by decide) (by decide) 1

end J2.ThreeNineteen
