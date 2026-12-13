module

public import J2.OneSixtyFive.End
public import J2.OneSixtyEight.Seven
public import J2.Poles.Light

/-! # Sevenfold columns of both degree ratios at 180

The ordinary and mixed moment obstructions apply after lowering the
outer slopes, even with a nonconstant highest coefficient.
-/

@[expose] public section
noncomputable section
namespace J2.OneEighty
open Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {J z : K}
    {f W : Polynomial K}

section
open OneSixtyEight.Seven

theorem tie44 (h : Principal 2 3 4 3 12 7 8 P Q f W J) :
    Tie P Q 2 3 7 1 2 := by
  have ht := h.chart (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem seven44 (h : Principal 2 3 4 3 12 7 8 P Q f W J)
    (hp : CornerBound (dir 1 (↑(4+1:ℕ))) P 8 24)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) : False := by
  have hh : W.coeff 4 ≠ 0 := by
    have ht := tie44 h
    obtain ⟨Z,hw,he⟩ := quotient_of h hs ht
    obtain ⟨u,σ,_,t,hσ⟩ := realize_of h.monic h.root h.first h.second ht h.equation h.jn hw
    exact fun hz => hσ.fourth (by rw [t.z.read 4 6 rfl,he,hz,mul_zero])
  obtain ⟨U,V,g,hU⟩ := h.lower hh (by decide) hp
  have hV := g.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hU
  have ht := tie44 g
  obtain ⟨Z,ha,_⟩ := quotient_of g hs ht
  obtain ⟨u,σ,_,t,hσ⟩ := realize_of g.monic g.root g.first g.second ht g.equation g.jn ha
  have hn : entry Z 5 4 ≠ 0 := by
    intro hz
    exact hσ.fifth (by rw [t.z.read 5 4 rfl,hz,mul_zero])
  have hd := constraint ⟨hU,g.poly.height⟩ ⟨hV,g.secondHeight⟩ g.poly.origin
    g.equation ha.box ha.wt ha.relation hn
  apply hσ.det
  rw [t.z.read 5 4 rfl,t.z.read 6 2 rfl,t.z.read 7 0 rfl]
  linear_combination u^2*hd

theorem exclude44 (h : Branch P Q H z 60 2 3 44 12 4 1 4 3 7)
    (w : Normal P Q 2 3 48 12) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 8) rfl (.inl (by decide))
  apply seven44 g hp
  intro t ht
  rw [ho]
  exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using ht)

end

section
open OneSixtyFive.Seven

theorem tie24 (h : Principal 3 5 3 2 9 7 9 P Q f W J) :
    Tie P Q 3 5 7 2 5 := by
  have ht := h.chart (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 2 5) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem seven24 (h : Principal 3 5 3 2 9 7 9 P Q f W J)
    (hp : CornerBound (dir 1 (↑(3+1:ℕ))) P 9 27)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) : False := by
  have hh : W.coeff 6 ≠ 0 := by
    have ht := tie24 h
    obtain ⟨A,B,hw,he⟩ := quotients_of h hs ht
    obtain ⟨u,v,σ,_,_,t,hσ⟩ :=
      realize_of h.monic h.deg h.clock h.root h.first h.second ht h.equation h.jn hw
    exact fun hz => hσ.sixth (by rw [t.b.read 6 5 (by decide) (by decide),he,hz,mul_zero])
  obtain ⟨U,V,g,hU⟩ := h.lower hh (by decide) hp
  have hV := g.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hU
  have ht := tie24 g
  obtain ⟨A,B,hw,_⟩ := quotients_of g hs ht
  obtain ⟨u,v,σ,_,_,t,hσ⟩ :=
    realize_of g.monic g.deg g.clock g.root g.first g.second ht g.equation g.jn hw
  obtain ⟨ha,hb⟩ := OneSixtyFive.Seven.mixed ⟨hU,g.poly.height⟩ ⟨hV,g.secondHeight⟩ g.poly.origin g.other_top
    g.equation hw.boxA hw.boxB hw.wa hw.wb hw.divA hw.divB
  have hn : entry A 4 3 ≠ 0 := by
    intro hz
    exact hσ.firstMoment (by rw [t.a.read 4 3 (by decide) (by decide),hz,mul_zero])
  exact hσ.impossible (t.moments hσ ha (hb hn))

theorem exclude24 (h : Branch P Q H z 36 3 5 24 9 3 1 3 2 7)
    (w : Normal P Q 3 5 27 9) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 9) rfl (.inl (by decide))
  apply seven24 g hp
  intro t ht
  rw [ho]
  exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using ht)

end
end J2.OneEighty
