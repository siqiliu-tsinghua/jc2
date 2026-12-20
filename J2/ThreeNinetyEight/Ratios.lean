module

public import J2.ThreeNinetyEight.Table
public import J2.PowerTrace.Budget
import J2.GD.QuadraticFirst

/-! # Taylor moments at the short terminal angles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track3 (g : Routed P Q H z 5 12 24 9 24 9 3 1 3 2 5 ⟨24,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 5).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 2) (q := 1) (i := 7) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 165) rfl (F := 396) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 12) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 12) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide)
  exact GD.quadratic_first_residue (q := 7) (w := 1) (p := 1) (j := 2) (e := 2)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

theorem track8 (g : Routed P Q H z 2 11 28 8 28 8 4 1 4 3 6 ⟨28,4,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 5) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 6).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 5) (q := 1) (i := 7) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 72) rfl (F := 396) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 11) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 7 11) rfl (d := 2) rfl (by decide)
    (w := 4) rfl (by decide)
  exact GD.linear_residue (q := 7) (d := 1) (w := 4) (p := 1) (j := 5) (e := 1)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

end J2.ThreeNinetyEight
