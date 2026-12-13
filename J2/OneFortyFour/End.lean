module

public import J2.Path.Apply
public import J2.OneFortyFour.Table
public import J2.OneFortyFour.Proof.End
public import J2.OneFortyFour.Triple

/-! # Closing the four tracks at degree 144 -/

@[expose] public section
namespace J2.OneFortyFour
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem exclude36 (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) : False := by
  obtain ⟨_,_,t⟩ := trimmed h
  exact Proof.impossible t.solution

theorem excludeRoute (h : Routed P Q H z 2 3 36 12 24 9 3 1 3 2 8
    ⟨36,12,[(⟨36,12,4,1,12⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := h.legs
  obtain ⟨_,_,g⟩ := hs.head.realize
  exact exclude24 h.toBranch g

theorem exclude (t : Track) (ht : t ∈ closedTracks 144 146) : t.excluded K := by
  rw [to146] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> intro P Q H z h
  · exact excludeRoute h
  · exact exclude108 h.toBranch
  · exact exclude33 h.toBranch h.centered.toNormal
  · exact exclude36 h.toBranch

end J2.OneFortyFour
