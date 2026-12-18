module

public import J2.Wide378.Check
public import J2.TwentyOne.End

/-! # Realization of the two remaining positive splittings -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

theorem option24 {u v d e j : ℕ} {l : List ℕ}
    (h : (⟨u,v,d,e,j,l⟩ : Choice) ∈ live 2 3 18 2 24 0 1 24) :
    u = 2 ∧ v = 3 ∧ d = 6 ∧ e = 4 ∧ j = 0 ∧ l = [8] := by
  rwa [choices24,List.mem_singleton,Choice.mk.injEq] at h

theorem opening24 (h : Chart P Q 2 3 18 2 24) :
    ∃ H L, Tie P Q 2 3 24 2 3 ∧ Cut 2 3 18 2 24 2 3 6 4 ∧ Split P Q H 2 3 24 2 3 ∧
      Orbits (GD.unitLeading (col H)) L 3 0 ∧ Opposite.masses L = [8] := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := option24 hL
  rw [h₀] at ho
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ⟨H,L,t,c,s,ho,hl⟩

theorem option30 {u v d e j : ℕ} {l : List ℕ}
    (h : (⟨u,v,d,e,j,l⟩ : Choice) ∈ live 2 3 18 2 30 0 1 30) :
    u = 1 ∧ v = 2 ∧ d = 6 ∧ e = 3 ∧ j = 0 ∧ l = [11,1,1,1,1] := by
  rwa [choices30,List.mem_singleton,Choice.mk.injEq] at h

theorem opening30 (h : Chart P Q 2 3 18 2 30) :
    ∃ H L, Tie P Q 2 3 30 1 2 ∧ Cut 2 3 18 2 30 1 2 6 3 ∧ Split P Q H 2 3 30 1 2 ∧
      Orbits (GD.unitLeading (col H)) L 2 0 ∧ Opposite.masses L = [11,1,1,1,1] := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t c hlt s hm
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := option30 hL
  rw [h₀] at ho
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ⟨H,L,t,c,s,ho,hl⟩

end J2.Wide378
