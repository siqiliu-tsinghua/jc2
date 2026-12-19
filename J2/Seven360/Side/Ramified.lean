module

public import J2.Seven360.Side.Satellite
public import J2.Path.SideOrbits

/-! # The common index from the ramified crossing -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open CommonRow Cluster

abbrev Route (P Q H : Plane K) (z : K) :=
  Routed P Q H z 2 3 96 24 44 12 4 1 4 3 7 ⟨96,12,[(⟨96,24,13,3,12⟩,[4])]⟩

abbrev ParentFace (P Q L : Plane K) :=
  PositiveSide P Q L 2 3 120 96 24 44 12 13 3 4 24 10

abbrev outer (P : Plane K) (m : ℕ) (a : K) :=
  MvPolynomial.C a*reindex (mixed 13 3) m 1 P

theorem index102 {α β : K} (g : Route P Q H z) (p : ParentFace P Q L)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (h : Face 2 3 24 10 24 (outer P 48 α) (outer Q 72 β) f J)
    (hz : f.rootMultiplicity 0 = 12) :
    Index 2 3 24 110 (outer P 48 α) (outer Q 72 β) f 102 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by omega) (by omega)
  suffices i = 102 by rwa [← this]
  obtain ⟨hp,hu⟩ := gap (a := 1) p.first.bound g.leading_left.bound rfl rfl α (B := 12)
  obtain ⟨hq,hw⟩ := gap (a := 1) p.second.bound g.leading_right.bound rfl rfl β (B := 12)
  obtain ⟨_,_,_,he,hl,⟨u,hu₀,h₁⟩,⟨v,hv₀,h₂⟩,_⟩ := original g.toBranch ha hb
  have hh : Column 2 3 12 51 (focus 1 1 24 (outer P 48 α))
      (focus 1 1 36 (outer Q 72 β)) (col H) := by
    refine ⟨by decide,by decide,by decide,he,hl,⟨u,hu₀,?_⟩,⟨v,hv₀,?_⟩,J,h.jn,?_⟩
    · exact (congrArg border hu).trans ((border_ramify (by decide : 0 < 3) _).trans h₁)
    · exact (congrArg border hw).trans ((border_ramify (by decide : 0 < 3) _).trans h₂)
    have hj := inward_source hp hq h.equation
    simpa only [Int.cast_one,one_mul] using! hj
  have h₀ : center (0:K) = AlgHom.id K (Plane K) := by ext j; fin_cases j <;> simp [center]
  obtain ⟨_,j,he',ht⟩ := hi.descend (a := 1) (b := 1) (c := 1) hz
    (by rw [h₀]; exact .refl) (by decide) (by decide) (by decide)
    (by simpa [outer] using hp) (by simpa [outer] using hq) hh g.col_degree
  rw [ht.last (z := z^4) (by rw [g.col_order]; decide)] at he'
  omega

end Side

end J2.Seven360
