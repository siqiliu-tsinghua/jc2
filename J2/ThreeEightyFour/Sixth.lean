module

public import J2.ThreeEightyFour.Table
public import J2.CommonRow.Compatible
public import J2.Path.SideOrbits
public import J2.Cluster.Normalized

/-! # The crossing of index 170 and the exterior roots of order four -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G L : Plane K} {J u v w p q z a b α β : K}
    {f g M : K[X]} {i : ℕ}

namespace SevenSide

abbrev Route (P Q H : Plane K) (z : K) :=
  Routed P Q H z 2 3 104 24 28 8 4 1 4 3 7 ⟨104,8,[(⟨104,24,19,4,8⟩,[4])]⟩

abbrev ParentFace (P Q L : Plane K) :=
  PositiveSide P Q L 2 3 128 104 24 28 8 19 4 4 40 15

abbrev outer (P : Plane K) (m : ℕ) (a : K) :=
  MvPolynomial.C a*reindex (mixed 19 4) m 1 P

theorem index170 {α β : K} (g : Route P Q H z) (p : ParentFace P Q L)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (h : Face 2 3 40 15 24 (outer P 80 α) (outer Q 120 β) f J)
    (hz : f.rootMultiplicity 0 = 8) :
    Index 2 3 40 185 (outer P 80 α) (outer Q 120 β) f 170 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by omega) (by omega)
  suffices i = 170 by rwa [← this]
  obtain ⟨hp,hu⟩ := gap p.first.bound g.leading_left.bound rfl rfl α (B := 8) (a := 3)
  obtain ⟨hq,hw⟩ := gap p.second.bound g.leading_right.bound rfl rfl β (B := 8) (a := 3)
  obtain ⟨_,_,_,he,hl,⟨u,hu₀,h₁⟩,⟨v,hv₀,h₂⟩,_⟩ := original g.toBranch ha hb
  have hh : Column 2 3 16 68 (focus 3 1 16 (outer P 80 α))
      (focus 3 1 24 (outer Q 120 β)) (col H) := by
    refine ⟨by decide,by decide,by decide,he,hl,⟨u,hu₀,?_⟩,⟨v,hv₀,?_⟩,J,h.jn,?_⟩
    · exact (congrArg border hu).trans ((border_ramify (by decide : 0 < 4) _).trans h₁)
    · exact (congrArg border hw).trans ((border_ramify (by decide : 0 < 4) _).trans h₂)
    have hj := inward_source hp hq h.equation
    simpa only [Int.cast_one,one_mul] using! hj
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he',ht⟩ := hi.descend (a := 3) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by decide) (by decide)
    (by simpa [outer] using hp) (by simpa [outer] using hq) hh g.col_degree
  rw [ht.last (z := z^4) (by rw [g.col_order]; decide)] at he'
  omega

end SevenSide

open SevenSide in
theorem track6 (g : Routed P Q H z 2 3 104 24 28 8 4 1 4 3 7 ⟨104,8,[(⟨104,24,19,4,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,M,p,ho,hl⟩ := hp.head.orbits
  have hh : 24 = 8+4*l := p.rise
  obtain rfl : l = 4 := by omega
  change ParentFace P Q L at p
  obtain ⟨a,b,J,ha,hb,t⟩ := p.coordinates
  have hi := index170 g p ha hb t ho.order_zero
  obtain ⟨w,_,hw⟩ := Cluster.realize p.col_ne ho (show 4 ∈ masses M by simp [hl])
  have hz := (GD.unit_order p.col_ne w).trans hw
  have hc := t.chart hz (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hi.choices hz hc hc.parent_index (by decide +kernel)
  rw [show (live 2 3 40 15 4 0 1 4).filter (compatible 2 3 40 170) = [] by decide +kernel] at h
  exact List.not_mem_nil h

end J2.ThreeEightyFour
