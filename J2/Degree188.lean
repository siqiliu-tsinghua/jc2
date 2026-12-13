module

public import J2.Degree179
public import J2.OneEighty.Table
public import J2.OneEighty.Wide
public import J2.OneEighty.Eight
public import J2.OneEighty.Nine
public import J2.OneEighty.Seven
public import J2.OneEighty.Quint
public import J2.Twin.Double
public import J2.Twin.End
public import J2.TwoRoots.Short
public import J2.FourFive.End
public import J2.Eleven.End

/-! # The Jacobian conjecture through degree 188 -/

@[expose] public section
namespace J2
open Sieve

theorem OneEighty.exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (t : Track) (ht : t ∈ closedTracks 180 188) : t.excluded K := by
  rw [to188] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,_,s⟩ := hp.head.realize
    exact Twin.exclude2 g.toBranch s
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,_,s⟩ := hp.head.realize
    exact Twin.exclude3 g.toBranch s
  · exact OneEighty.exclude24 g.toBranch g.centered.toNormal
  · exact OneEighty.Quint.exclude g.toBranch
  · exact FourFive.exclude g.toBranch
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,_,s⟩ := hp.head.realize
    exact OneEighty.exclude33 g.toBranch s
  · exact Eleven.exclude g.toBranch
  · exact OneEighty.exclude36 g.toBranch g.centered.toNormal
  · exact OneEighty.exclude42 g.toBranch g.centered.toNormal
  · exact OneEighty.exclude44 g.toBranch g.centered.toNormal
  · exact TwoRoots.exclude_180 g.toBranch

theorem MinBad.one_hundred_eighty_nine_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 189 ≤ Q.totalDegree :=
  h.skip (lo := 180) (hi := 188) h.one_hundred_eighty_le OneEighty.exclude

theorem jc2_le_188 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 188 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 189 ≤ 188 by decide) (h.one_hundred_eighty_nine_le.trans hd)

end J2
