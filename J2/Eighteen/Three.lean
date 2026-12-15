module

public import J2.Eighteen.Nine
public import J2.TwoSixteen.Halves
public import J2.Residue.Descend

/-! # The contribution of a triple root in the quartic cover -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}

theorem triple (h : Chart P Q 2 3 6 7 3) (hv : Value Q (P^3) 9 300 17 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  have hlist : live 2 3 6 7 3 0 1 3 = [⟨3,2,3,11,1,[1]⟩] := by decide +kernel
  simp only [hlist,List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact TwoSixteen.halves (k := 1) g t u s ho hl (hv.power_path (by decide) path)
    (Or.inr rfl) (by decide) (by decide) (by decide)

end J2.Eighteen
