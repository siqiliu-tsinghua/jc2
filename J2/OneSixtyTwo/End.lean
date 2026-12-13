module

public import J2.OneSixtyTwo.Between
public import J2.OneSixtyTwo.Table
public import J2.Direct.Three.End
public import J2.Path.Apply

/-! # The direct triple and the intermediate side through degree 164 -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem Direct.Three.exclude (h : Branch P Q H z 16 7 10 12 4 4 1 4 3 3) : False :=
  Direct.exclude Direct.three (by decide) Direct.Three.impossible h

namespace OneSixtyTwo

theorem excludeRoute (h : Routed P Q H z 2 3 42 12 24 9 3 1 3 2 8
    ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := h.legs
  obtain ⟨_,_,g⟩ := hs.head.realize
  exact exclude_pair h.toBranch g

theorem exclude (t : Track) (ht : t ∈ closedTracks 160 164) : t.excluded K := by
  rw [to164] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z h
  · exact Direct.Three.exclude h.toBranch
  · exact excludeRoute h

end OneSixtyTwo
end J2
