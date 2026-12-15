module

public import J2.TwinNine.Response
public import J2.CommonRow.Crossing
public import J2.Path.SideOrbits

/-! # The two ninth-order branches on the degree 288 intermediate edge -/

@[expose] public section
noncomputable section
namespace J2.TwinNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K]
    {P Q H R T U V W A B : Plane K} {f g l L : K[X]} {u v w z a b c δ J : K}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [IsAlgClosed K]

theorem reverse (h : Face 2 3 30 5 18 P Q f J) (hp : Level (dir 1 7) P 36)
    (hq : Level (dir 1 7) Q 54) : AtIndex P Q 36 180 33 0 := by
  have ht : Bound (dir 1 ↑(7:ℕ)) P (↑(36:ℕ)*↑(7:ℕ)) := hp
  have hm : MonicY P 36 := by
    refine ⟨ht.axis_of_level (by decide),?_⟩
    have hd : (f^2).natDegree = 36 := by rw [natDegree_pow,h.degree]
    rw [ht.slice_corner,h.first,← hd,coeff_natDegree,(h.monic.pow 2).leadingCoeff,map_one]
  obtain ⟨R,t⟩ := table hm (by decide) (by decide : 0 < 7) ht (n := 54) hq
  simpa only [pow_one] using t.power_vanish (i := 33) (j := 100) (G := 192) (H := 288)
    (p := 1) (by decide) (by decide) h.source (by decide) rfl rfl
    (by decide) rfl (by decide) 180

theorem fourth (g : Routed P Q H z 2 3 78 18 24 9 3 1 3 2 8
    ⟨78,6,[(⟨78,18,6,1,6⟩,[9])]⟩) : False := by

  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨a,b,J,ha,hb,h⟩ := s.coordinates
  have h₀ : (GD.unitLeading (col T)).rootMultiplicity 0 = 9 := ho.order_zero
  obtain ⟨w,hw,h₉⟩ := Cluster.realize s.col_ne ho
    (show 9 ∈ Opposite.masses L by simp [hl])
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have hp : Bound (mixed 6 1) P ↑(2*30:ℕ) := s.first.bound
  have hq : Bound (mixed 6 1) Q ↑(3*30:ℕ) := s.second.bound
  have he : i*3 = 30*13 := hi.crossing (a := 3) (v := 6) (α := a) (β := b) g.toBranch
    hp hq ha hb h₀ rfl rfl (by decide) (by decide)
  have hh' : i = 130 := by omega
  subst i
  have hu := hp.column_at (γ := 7) (n := 36) s.degrees.left rfl rfl
  have hv := hq.column_at (γ := 7) (n := 54) s.degrees.right rfl rfl
  exact noncancel h hw h₀ ((GD.unit_order s.col_ne w).trans h₉) hi
    (reverse h (hu.C_mul a) (hv.C_mul b))

end J2.TwinNine
