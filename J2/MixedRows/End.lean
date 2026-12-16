module

public import J2.MixedRows.LeftEnd
public import J2.MixedRows.RightEnd
public import J2.MixedRows.Reflection
public import J2.FiveRows.End

/-! # The last mixed fivefold orbit and the full six-fifths branch -/

@[expose] public section
namespace J2.MixedRows
open Polynomial Sixteen

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem impossible_rows [CharP K 103] {T : Board K} (g : Complete T) : False := by
  rcases split_cases g.toReduced (Eliminate.factors g.solution) with hc|⟨V,hv,hs⟩
  · exact Eliminate.excludeLeft g hc
  apply reflection hv hs
  intro W hw he
  exact Eliminate.negative hw.solution he.1 he.2

variable [CharZero K] {P Q H R : Plane K} {z b J : K} {f L : K[X]}

theorem mixed (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40)
    (hs : Opposite.masses L = [2,1]) : False := by
  obtain ⟨O,T,hO,hT⟩ := specialize h hl hs
  let _ := Good.closed_residue O
  exact impossible_rows hT

theorem impossible (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 16) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,g,hl,hs⟩ := FiveRows.remaining h
  exact mixed g hl hs

end J2.MixedRows
