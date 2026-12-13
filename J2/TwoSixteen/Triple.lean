module

public import J2.TwoSixteen.Integer
public import J2.TwoSixteen.Halves
public import J2.Residue.Descend

/-! # Eliminating all splittings of a triple point by two complementary residues -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

/-- At a triple point, the zero coefficients for Q/P and P³/Q rule out
complementary lists of children. The same shifts must be used for both. -/
theorem triple (h : Chart P Q 2 3 18 9 3)
    (hx : Value P Q 6 240 25 0) (hy : Value Q (P^3) 9 240 59 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index
    (grid_one _) (grid_one _) t u hlt s hm
  have hlist : live 2 3 18 9 3 0 1 3 =
      [⟨3,1,9,6,2,[1]⟩,⟨3,1,9,6,1,[2]⟩,⟨3,1,9,6,0,[2,1]⟩,⟨11,2,3,7,1,[1]⟩] := by
    decide +kernel
  simp only [hlist,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hL
  have hx' := hx.shifts (by decide) path
  have hy' := hy.power_path (by decide) path
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
    ⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  · exact integer g t u s h₀ hx'
  · obtain ⟨z,_,hz⟩ := Cluster.realize (s.col_ne t.bp) ho (show 2 ∈ masses L by simp [hl])
    exact integer g t u s hz hx'
  · obtain ⟨z,_,hz⟩ := Cluster.realize (s.col_ne t.bp) ho (show 2 ∈ masses L by simp [hl])
    exact integer g t u s hz hx'
  · rw [h₀] at ho
    exact eleven_halves g t u s ho hl hy'

end J2.TwoSixteen
