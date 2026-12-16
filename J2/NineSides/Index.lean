module

public import J2.TwinNine.End

/-! # The common index of a ninefold crossing excludes a twelvefold companion -/

@[expose] public section
noncomputable section
namespace J2.NineSides
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

theorem twelve_options : live 2 3 21 4 21 0 1 12 =
    [⟨5,3,3,7,0,[1,1,1,1]⟩,⟨8,5,9,12,2,[2]⟩] := by
  decide +kernel

variable [IsAlgClosed K]

theorem twelve (h : Face 2 3 21 4 21 P Q f J) (hz : f.rootMultiplicity z = 12)
    (hi : Index 2 3 21 101 P Q f 91) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,hend|⟨hlt,H,s,hm⟩⟩ := (h.chart hz (by decide)).resolve
  · exact absurd (g.gridEnd t c hend (grid_one _) (grid_one _)) (by decide +kernel)
  have hp : Parent U 2 21 21 := fun _ _ h _ => h
  obtain ⟨L,ho,hl⟩ := Cluster.split g hp (grid_one _) (grid_one _) t c hlt s hm
  rw [twelve_options] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,_,hL⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho
      (show 1 ∈ Opposite.masses L by simp [hL])
    have he := hi.exact_of_split hz path g t c s (w := x)
      (by rw [hx]; decide) (by rw [hx]; decide) (by rw [hx]; decide)
    omega
  have he := hi.exact_of_split hz path g t c s (w := 0)
    (by rw [h₀]; decide) (by rw [h₀]; decide) (by rw [h₀]; decide)
  omega

theorem common {m : ℕ} (g : Branch P Q H z 105 2 3 24 9 3 1 3 2 8)
    (s : PositiveSide P Q T 2 3 105 84 21 24 9 5 1 m 21 4)
    (h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 9) :
    ∃ U V J, Face 2 3 21 4 21 U V (GD.unitLeading (col T)) J ∧
      Index 2 3 21 101 U V (GD.unitLeading (col T)) 91 ∧
      Level (dir 1 6) U 42 ∧ Level (dir 1 6) V 63 := by
  obtain ⟨a,b,J,ha,hb,h⟩ := s.coordinates
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 5 1) P ↑(2*21:ℕ) := s.first.bound
  have hq : Bound (mixed 5 1) Q ↑(3*21:ℕ) := s.second.bound
  have he : i*3 = 21*13 := hi.crossing (a := 2) (v := 5) (α := a) (β := b) g
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have hh : i = 91 := by omega
  subst i
  have hu := hp.column_at (γ := 6) (n := 42) s.degrees.left rfl rfl
  have hv := hq.column_at (γ := 6) (n := 63) s.degrees.right rfl rfl
  exact ⟨_,_,_,h,hi,hu.C_mul a,hv.C_mul b⟩

theorem eighth (g : Routed P Q H z 2 3 84 21 24 9 3 1 3 2 8
    ⟨84,21,[(⟨84,21,5,1,21⟩,[12])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨_,_,_,h,hi,_⟩ := common g.toBranch s ho.order_zero
  obtain ⟨w,_,hw⟩ := Cluster.realize s.col_ne ho (show 12 ∈ Opposite.masses L by simp [hl])
  exact twelve h ((GD.unit_order s.col_ne w).trans hw) hi

end J2.NineSides
