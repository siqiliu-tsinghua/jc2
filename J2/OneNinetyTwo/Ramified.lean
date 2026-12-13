module

public import J2.Residue.Descend
public import J2.Poles.PairedValue

/-! # A split at 7/2 gives no contribution to the twentieth residue -/

@[expose] public section
noncomputable section
namespace J2.OneNinetyTwo
open Residue Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {v : K} {L : Polynomial K}

theorem after_half (h : Chart P Q 3 4 4 5 2) (x : Value P Q 6 100 5 v) : v = 0 := by
  by_contra hv
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  rw [show live 3 4 4 5 2 0 1 2 = [⟨1,2,6,9,0,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  obtain ⟨z,w,m,hw,hp,hr,hy⟩ := (x.shifts (by decide) path).descend hv g.rp g.kp t s
    (j := 7) (M := 100) (by decide) (by decide) (by decide)
  have hz := ho.order_of_singleton (s.col_ne t.bp) h₀ h₁ (z := z) (by omega)
  have : m = 1 := hr.symm.trans hz
  rw [this] at hy
  have g' := g.child t u s z hz (by decide)
  obtain ⟨U',V',p,_,t'⟩ := g'.forced (a := 11) (b := 2) (by decide +kernel)
    (by decide) (by decide)
  exact hw ((hy.shifts (by decide) p).early (by decide) t'.ap t'.bp t'.first t'.second
    (by decide) (by decide))

theorem ramified (g : Chart P Q 3 4 16 6 4) (t : Tie P Q 3 4 4 7 2)
    (u : Cut 3 4 16 6 4 7 2 4 5) (s : Split P Q H 3 4 4 7 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 ((col H).rootMultiplicity 0))
    (h₀ : (col H).rootMultiplicity 0 = 0) (h₂ : masses L = [2])
    (x : Value P Q 12 300 20 v) : v = 0 := by
  by_contra hv
  obtain ⟨z,w,m,hw,hp,hr,hy⟩ := x.descend hv g.rp g.kp t s (j := 5) (M := 100)
    (by decide) (by decide) (by decide)
  have hz := ho.order_of_singleton (s.col_ne t.bp) h₀ h₂ (z := z) (by omega)
  have : m = 2 := hr.symm.trans hz
  rw [this] at hy
  exact hw (after_half (g.child t u s z hz (by decide)) hy)

end J2.OneNinetyTwo
