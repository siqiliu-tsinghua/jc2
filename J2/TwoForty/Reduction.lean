module

public import J2.TwoForty.Table
public import J2.TwoForty.First
public import J2.TwoForty.Twins.Double
public import J2.TwoForty.Twins.Quarter
public import J2.TwoForty.Nine
public import J2.TwoForty.Fifth
public import J2.TwoForty.Sixth
public import J2.TwoForty.Seventh
public import J2.TwoForty.Eighth
public import J2.TwoForty.Ninth
public import J2.TwoForty.Tenth
public import J2.TwoForty.Twelfth
public import J2.TwoForty.Thirteenth
public import J2.TwoForty.Fourteenth
public import J2.TwoForty.Fifteenth

/-! # Reduction through degree 242 to the fifteenfold track -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Sieve

theorem reduce {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (t : Track) (ht : t ∈ remaining 240 242)
    (hn : t ≠ track 2 3 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩ [60]) :
    t.excluded K := by
  rw [to242] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro P Q H z g
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    exact first g.toBranch s
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    exact Twins.second g.toBranch s
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    exact Twins.third g.toBranch s
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    have hl : l = 3 := by have : 12 = 9+1*l := s.rise; omega
    subst l
    exact fourth s
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    exact fifth g.toBranch s
  · exact sixth g
  · exact seventh g.toBranch g.centered.toNormal
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    have hl : l = 3 := by have : 15 = 12+1*l := s.rise; omega
    subst l
    exact eighth s
  · exact ninth g
  · obtain ⟨_,_,hp⟩ := g.legs
    obtain ⟨_,l,s⟩ := hp.head.realize
    exact tenth g.toBranch s g.centered
  · exact eleventh g.toBranch
  · exact twelfth g.toBranch g.centered.toNormal
  · exact thirteenth g.toBranch g.centered
  · exact fourteenth g.toBranch
  · exact fifteenth g.toBranch g.centered.toNormal
  exact hn rfl

end J2.TwoForty
