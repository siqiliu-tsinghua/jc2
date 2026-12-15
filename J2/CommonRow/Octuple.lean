module

public import J2.CommonRow.Crossing
public import J2.Path.SideOrbits
public import J2.Cluster.Unique

/-! # Incompatible common indices for the 288/216 crossing and the octuple centre -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

theorem eight_choices : live 3 4 12 5 8 0 1 8 =
    [⟨7,5,4,18,3,[1]⟩,⟨10,7,4,25,1,[1]⟩] := by decide +kernel

theorem eight (h : Face 3 4 12 5 12 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hi : Index 3 4 12 79 P Q f i) : i = 30 ∨ i = 9 := by
  have hh := h.chart hz (by decide)
  obtain ⟨U,V,a,b,d,e,path,g,t,c,hend|⟨hlt,H,s,hm⟩⟩ := hh.resolve
  · exact absurd (g.gridEnd t c hend (grid_one _) (grid_one _)) (by decide +kernel)
  have hp : Parent (center z P) 3 12 8 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq hz) z
  obtain ⟨L,_,hl⟩ := Cluster.split g (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [eight_choices] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩ | ⟨rfl,rfl,rfl,rfl,h₀,_⟩
  all_goals
    have he := hi.exact_of_split hz path g t c s (w := 0) (by rw [h₀]; decide)
      (by rw [h₀]; decide) (by rw [h₀]; decide)
    omega

/-- The crossing gives 75. Neither of the two possible octuple splits
can have this common index. -/
theorem second (g : Routed P Q H z 3 4 60 12 12 4 4 1 4 3 3
    ⟨60,12,[(⟨60,12,6,1,12⟩,[8])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,l,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨a,b,J,ha,hb,h⟩ := s.coordinates
  have h₀ := ho.order_zero
  obtain ⟨w,_,h₈⟩ := Cluster.realize s.col_ne ho
    (show 8 ∈ Opposite.masses L by simp [hl])
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 6 1) P 36 := s.first.bound
  have hq : Bound (mixed 6 1) Q 48 := s.second.bound
  have he := Index.crossing (a := 2) (v := 6) (α := a) (β := b) hi g.toBranch
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have ht := eight h ((GD.unit_order s.col_ne w).trans h₈) hi
  omega

end J2.CommonRow
