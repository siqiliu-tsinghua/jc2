module

public import J2.OneNinetyTwo.Table
public import J2.OneNinetyTwo.Triples
public import J2.OneNinetyTwo.Eleven
public import J2.OneNinetyTwo.Twelve
public import J2.OneNinetyTwo.Doubles
public import J2.Path.Apply

/-! # Reduction of degrees 192 through 195 to the two sevenfold centers -/

@[expose] public section
namespace J2.OneNinetyTwo
open Sieve

def lastTrack := track 2 3 56 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩ [28,28]

theorem reduce {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (last : lastTrack.excluded K) :
    ∀ t ∈ closedTracks 192 195, t.excluded K := by
  intro t ht
  rw [to195] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,_,s⟩ := hp.head.realize
    exact triples g.toBranch s
  · exact last g
  · exact eleven g.toBranch g.centered.toNormal
  · exact twelve g.toBranch
  · exact five_pairs g.toBranch
  · exact pairs g.toBranch

end J2.OneNinetyTwo
