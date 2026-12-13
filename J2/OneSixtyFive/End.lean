module

public import J2.OneSixtyFive.SevenCap
public import J2.OneSixtyFive.Realization
public import J2.OneSixtyFive.Corner.Final
public import J2.OneSixtyFive.Column
public import J2.OneSixtyFive.Table
public import J2.Path.Apply

/-! # Both degree pairs at 165 -/

@[expose] public section
namespace J2.OneSixtyFive
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
  {f : Polynomial K} {J z : K}

namespace Seven

theorem Data.ready (h : Data P Q R f J) : Ready P Q R f J := by
  obtain ⟨A,B,hw,he⟩ := h.quotients
  obtain ⟨u,v,σ,_,_,t,hσ⟩ := realize h hw
  refine ⟨h,fun hz => hσ.sixth ?_⟩
  rw [t.b.read 6 5 (by decide) (by decide),he,hz,mul_zero]

theorem Data.impossible (h : Data P Q R f J) : False := by
  obtain ⟨U,V,S,g,hU,hV⟩ := h.ready.box
  obtain ⟨A,B,hw,_⟩ := g.quotients
  obtain ⟨u,v,σ,_,_,t,hσ⟩ := realize g.toData hw
  obtain ⟨ha,hb⟩ := g.constraints hw hU hV
  have hn : entry A 4 3 ≠ 0 := by
    intro hz
    exact hσ.firstMoment (by rw [t.a.read 4 3 (by decide) (by decide),hz,mul_zero])
  exact hσ.impossible (t.moments hσ ha (hb hn))

end Seven

theorem exclude_seven (h : Branch P Q H z 33 3 5 24 9 3 1 3 2 7) : False := by
  obtain ⟨_,_,_,_,_,t⟩ := Seven.input h
  exact t.impossible

theorem exclude (t : Track) (ht : t ∈ closedTracks 165 167) : t.excluded K := by
  rw [to167] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z h
  · exact exclude_seven h.toBranch
  · exact exclude_ten (k := 2) h.toBranch
  · exact exclude_ten (k := 3) h.toBranch

end J2.OneSixtyFive
