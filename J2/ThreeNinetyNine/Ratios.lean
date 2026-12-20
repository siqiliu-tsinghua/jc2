module

public import J2.ThreeNinetyNine.Table
public import J2.PowerTrace.Budget
import J2.GD.QuadraticFirst

/-! # Taylor moments at the short terminal angles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyNine
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track1 (g : Routed P Q H z 5 19 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 4).card ≤ 1 := by have := h.count; omega
  have hv := h.ratio (p := 3) (q := 1) (i := 14) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 105) rfl (F := 399) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 14 19) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 14 19) rfl (d := 1) rfl (by decide)
    (w := 2) rfl (by decide)
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := 4)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

theorem track2 (g : Routed P Q H z 2 7 42 15 42 15 3 1 3 2 4 ⟨42,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 4).card ≤ 3 := by have := h.count; omega
  have hv := h.ratio (p := 3) (q := 1) (i := 5) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 114) rfl (F := 399) rfl (by decide) (by decide +kernel)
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

theorem track3 (g : Routed P Q H z 3 7 42 15 42 15 3 1 3 2 5 ⟨42,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := full_class g.toBranch (γ := 4) rfl rfl (l := 1)
    (by decide) (by decide) (by decide +kernel)
  have hc : (group f 5).card ≤ 2 := by have := h.count; omega
  have hv := h.ratio (p := 2) (q := 1) (i := 4) (N := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (E := 171) rfl (F := 399) rfl (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 7) rfl hc (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨A,B,T,x,t,hd,h₀,hdiv⟩ := h.read_ratio hv
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 4 7) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide)
  exact GD.quadratic_first_residue (q := 7) (w := 1) (p := 1) (j := 2) (e := 1)
    t.da t.db t.first t.second t.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

end J2.ThreeNinetyNine
