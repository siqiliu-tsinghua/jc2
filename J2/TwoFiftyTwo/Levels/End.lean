module

public import J2.TwoFiftyTwo.Levels.Infinity
public import J2.Section.Two
public import J2.Section.Terminal
public import J2.Poles.Five

/-! # Elimination of both degree-252 tracks with two equal levels -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {z t : K} {r k j : ℕ} {A : Polynomial K}

namespace Levels

theorem quartic (h : Branch P Q H z 36 2 7 15 6 3 1 3 2 4) :
    Section.Contact 3 6 20 (z^3) P Q := by
  have hc := h.col_chart
  obtain ⟨_,_,path,_,u⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨ha,hb,he⟩ := Section.terminal hc u (by decide) (by decide) rfl rfl
    (e := 6) (by decide) (n := 20) rfl (by decide)
  exact ⟨h.leading_left.bound,h.leading_right.bound,ha,hb,he⟩

theorem quintic (h : Branch P Q H z 36 3 7 15 6 3 1 3 2 5) :
    Section.Contact 3 9 20 (z^3) P Q := by
  have hc := h.col_chart
  obtain ⟨_,_,path,_,u⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 4 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨ha,hb,he⟩ := Section.terminal hc u (by decide) (by decide) rfl rfl
    (e := 9) (by decide) (n := 20) rfl (by decide)
  exact ⟨h.leading_left.bound,h.leading_right.bound,ha,hb,he⟩

theorem Profile.finish (a : Profile K r k j)
    (angle : ∀ {U V L : Plane K} {w : K}, Branch U V L w 36 r 7 15 6 3 1 3 2 k →
      Section.Contact 3 (r*3) 20 (w^3) U V)
    (g : Routed P Q H z r 7 30 6 15 6 3 1 3 2 k ⟨15,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨s,L,w,hs,u⟩ := a.shape.other h g.centered
  obtain ⟨p,hd,hp⟩ := a.deep h g.toBranch
  exact Section.exclude h.minimal.keller hs (angle g.toBranch) (angle u)
    (total_bound g.degrees.left) (d := 4) hp (by omega) (by decide)

end Levels

theorem first (g : Routed P Q H z 2 7 30 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩) : False :=
  Levels.four.finish Levels.quartic g

theorem second (g : Routed P Q H z 3 7 30 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩) : False :=
  Levels.five.finish Levels.quintic g

end J2.TwoFiftyTwo
