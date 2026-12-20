module

public import J2.Eightfold.Elimination.Same
public import J2.Eightfold.Elimination.Mixed

/-! # Contradiction for the fivefold orbit from the four rows -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K} {r s d t : K}

namespace Pencil
open Check.Exact Elimination

theorem impossible (p : Pencil F V B D u v w h l m) : False := by
  obtain ⟨r,s,d,t,q,hc⟩ := p.coordinate
  obtain ⟨x,y,z,j⟩ := p.coords hc
  obtain ⟨hδ,hne⟩ := p.compatibility q j
  obtain ⟨a,b,c,g,hr⟩ := p.rows q j
  have hb := j.total
  rcases j.cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,hl⟩
  · have hs : r+s+1 = 0 := by
      apply Same.force (l := l) (a := a) (b := b) (c := c) (g := g)
      · simpa [Same.q,Same.e,Same.f] using hr
      · apply eval_base
        simpa [Same.q] using hb
      · apply eval_delta
        simpa [Same.q,Same.e,Same.f] using hδ
    have hp : r*s = 1 := by
      linear_combination (r+s-1)/2*hs - hb/14
    apply hne
    unfold rightY leftY
    linear_combination 7*hb - 49*r^2*s^2*hs + 49*(r*s+1)*hp
  · apply Mixed.force (r := r) (l := l) (s := s) (a := a) (b := b) (c := c) (g := g)
    · simpa [Mixed.q,Mixed.e,Mixed.f] using hr
    · apply eval_base
      simpa [Mixed.q] using hb
    · apply eval_delta
      simpa [Mixed.q,Mixed.e,Mixed.f] using hδ
    · simpa [Mixed.label] using hl

end Pencil

end J2.Eightfold
