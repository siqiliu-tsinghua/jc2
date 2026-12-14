module

public import J2.GD.Triple34
public import J2.Residue.HalfZero
public import J2.Residue.Descend

/-! # The path of widths one half, five halves and thirteen fourths -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftySix
open Polynomial Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L : Polynomial K}

theorem six (g : Chart P Q 3 4 20 5 6) (hv : Value P (Q^3) 18 384 183 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  rw [show live 3 4 20 5 6 0 1 6 = [⟨5,2,10,5,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  obtain ⟨_,_,hc,hw⟩ := g.half_zero (l := 3) t u s ho h₁ (hv.power_shifts (by decide) path)
    (by decide) (by decide) (j := 91) (M := 256) (by decide) (by decide) rfl (by decide)
  exact GD.Triple34.exclude hc hw

theorem half (h : Chart P Q 3 4 16 3 12) (t : Tie P Q 3 4 12 1 2)
    (u : Cut 3 4 16 3 12 1 2 20 5) (g : Split P Q H 3 4 12 1 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 0) (hl : masses L = [6])
    (hv : Value P (Q^3) 36 512 146 0) : False := by
  obtain ⟨_,_,hc,hw⟩ := h.half_zero (l := 6) t u g ho hl hv
    (by decide) (by decide) (j := 183) (M := 384) (by decide) (by decide) rfl (by decide)
  exact six hc hw

end J2.TwoFiftySix
