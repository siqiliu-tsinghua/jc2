module

public import J2.Seven360.Cubic.Affine
public import J2.Seven360.Cubic.Site
public import J2.Seven345.Clock
public import J2.Seven345.Variation

/-! # The quartic complement and the pole of order three -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

open Seven345 Check

theorem Twins.contradiction (h : Twins P Q f J 18) (g : OpenRows P Q A₀ B₀)
    (alt : AtIndex P Q 54 300 6 0 ∧ Low P Q 18 4 ∨
      Seven345.Regular P Q f J ∧ Clearance 18 P Q A₀ B₀) : False := by
  obtain ⟨M,d⟩ := pair_factor h.toFace h.leftRoot h.rightRoot (d := 4) rfl
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  obtain ⟨v,σ,s⟩ := g.site h d e₀
  obtain ⟨w,τ,t⟩ := g.site h d e₁
  have ha := s.head
  have hb := t.head
  have hv := s.nz
  have hw := t.nz
  have hx := Angle.root s.leading
  have hy := Angle.root t.leading
  have hr : Seven345.ratio M ≠ 0 := div_ne_zero d.right d.left
  have hr' : 1*M.eval 1 = -Seven345.ratio M*(-1*M.eval 0) := by
    have := d.left
    unfold Seven345.ratio
    field_simp
  have hs := same_source ha hr hw hr' s.source_eq t.source_eq
  have hn : 1*M.eval 1/w^4 = -Seven345.ratio M*((v/w)^2)^2*(-1*M.eval 0/v^4) := by
    rw [hr']
    field_simp
  have hl := div_ne_zero ha (pow_ne_zero 4 hv)
  have hm := div_ne_zero hb (pow_ne_zero 4 hw)
  have hu : entry (atPoint 0 (-1) A₀) 4 3 ≠ 0 := by
    rw [s.amp_eq]
    exact mul_ne_zero hl (amp_ne hx)
  have ho : entry (atPoint 0 (-1) A₀) 4 3 = -entry (atPoint 1 1 A₀) 4 3 := by
    rcases alt with ⟨_,ht⟩|⟨reg,u⟩
    · exact g.opposite h (by decide) ht
    exact (reg.entries u hu).1
  rw [s.amp_eq,t.amp_eq] at ho
  have ham := amplitudes hl hn ho
  rcases alt with ⟨hz,_⟩|⟨reg,u⟩
  · have he := g.pole h (by decide) hz
    have h₀ := (g.local_bounds h e₀).2
    have h₁ := (g.local_bounds h e₁).2
    rw [← at_first (k := 40) (i := 6) (j := 4) h₁ 1 (by decide),
      ← at_first (k := 40) (i := 6) (j := 4) h₀ (-1) (by decide),
      s.six_eq,t.six_eq,total_pole hv hw hr'] at he
    exact no_pole hx hy hs ham ((mul_eq_zero.mp he.symm).resolve_left
      (div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hv)))
  obtain ⟨_,h₀,h₁,he⟩ := reg.entries u hu
  rw [eighth s,eighth t] at he
  have eq := same_angle hx hy hl hm ho he
  obtain ⟨c,hc⟩ := reg.toTwoEnds.common
  have hd := relative ha hw hr' (Seven345.shared s d reg.toTwoEnds e₀ hc) (Seven345.shared t d reg.toTwoEnds e₁ hc)
  have q₀ := Seven345.second s d reg.toTwoEnds e₀
  have q₁ := Seven345.second t d reg.toTwoEnds e₁
  rw [h₀,s.amp_eq] at q₀
  rw [h₁,t.amp_eq] at q₁
  rw [← eq] at hs ham hd q₁
  have hsource : Angle.source (value σ 83) ≠ 0 := by
    rw [s.source_eq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ha)))
      (pow_ne_zero _ hv)) h.jn
  obtain ⟨hp,hq⟩ := scales hs hsource ham (amp_ne hx)
  exact clock h.toFace d h.simple hp hq (corrections hx
    (by rw [hq,← pow_add]; exact hp) hd q₀ q₁ hl hm)

theorem Twins.boxed (h : Twins P Q f J 18) (hp : Box P 9 54) (hq : Box Q 15 90) : False := by
  have hr : Seven345.Regular P Q f J := ⟨⟨h.toFace,h.leftRoot,h.rightRoot,hp.right,hq.right,
    h.simple⟩,hp.left,hq.left⟩
  obtain ⟨A,B,g⟩ := hr.toTwoEnds.clear
  exact h.contradiction ⟨g.boxA.left,g.boxB.left,g.divA,g.divB⟩ (.inr ⟨hr,g⟩)

end Cubic

end J2.Seven360
