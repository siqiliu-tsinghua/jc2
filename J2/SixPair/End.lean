module

public import J2.SixPair.Two
public import J2.Path.Witness

/-! # The two windows give at most 616 against a required 618 -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue Pivot

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

variable {L : Type*} [Field L] [IsAlgClosed L]

theorem Window.single (h : Window U V z) (g : Window U V w) (hne : z ≠ w)
    (hv : (border V).natDegree = 42) (hd : Bound (dir 1 1) (delta v 28 U V) 55)
    (ht : entry (delta v 28 U V) 29 26 ≠ 0)
    (he : localJac 14 21 U V = MvPolynomial.C J*x K^40) (hj : J ≠ 0) (t : Point K L) :
    t.AtMost 288 (t.single 1 U V z) := by
  have hs := h.short g hne hv hd ht
  have hu := move_source (a := 1) (b := 1) (m := 14) (n := 21) h.first h.second he
    (E' := 0) (D' := 0) (j := 6) rfl rfl rfl
  have ha := Cusp.terminal t hs (d := 5) (by decide) (Pivot.ordinary hu) (by simpa using hj)
  exact t.transfer (i := 1) (a := 1) (b := 1) (m := 14) (n := 21) (j := 20)
    (by decide) (by decide) (by decide) h.first h.second h.order (by decide) rfl rfl ha

set_option maxRecDepth 4096 in
theorem Frame.split (g : Frame 1 P Q R f J) (h₁ : f.rootMultiplicity 1 = 6)
    (ht : tail v P Q = x K^29*T) (hz : z ≠ 0)
    (ho : (faceCol (dir 1 1) 28 P).rootMultiplicity 0 = 14)
    (hw : (faceCol (dir 1 1) 28 P).rootMultiplicity z = 14) : False := by
  have hp : Bound (dir 1 1) P 28 := g.table.first
  have hq : Bound (dir 1 1) Q 42 := g.table.second
  have h₂ := g.window ho
  have h₃ := g.window hw
  obtain ⟨hu,hv⟩ := g.back_degrees (n := 1) (by decide) hp hq
  obtain ⟨hd,hr⟩ := reversed_tail (n := 1) (e := 28) (l := 55) (i := 29) hp hq ht
    (g.tail_degree h₁ ht) (by decide) rfl rfl rfl
  have he : localJac 14 21 (retreat 1 1 28 P) (retreat 1 1 42 Q) =
      MvPolynomial.C (((-1:ℤ):K)*J)*x K^40 := by
    have h₄ : Bound (inward (-1) (-1)) P 28 := hp
    have h₅ : Bound (inward (-1) (-1)) Q 42 := hq
    have h := inward_source h₄ h₅ (show localJac 14 21 P Q = MvPolynomial.C J*x K^29 from g.equation)
    rw [show (-1:ℤ)*14+28 = 14 by decide,show (-1:ℤ)*21+42 = 21 by decide,
      show ((28:ℤ)+42+ -1+ -1*↑(29:ℕ)).toNat = 40 by decide] at h
    exact h
  have hj : ((-1:ℤ):K)*J ≠ 0 := by simpa using g.jn
  obtain ⟨L,_,_,⟨t⟩⟩ := Pivot.over K
  have hs := t.separate_local (by decide : 0 < 1) he hj
  have hh := t.pair (by decide : 0 < 1) hu (by decide) hs hz.symm h₂.order h₃.order
    (by decide) (by decide) (h₂.single h₃ hz.symm hv hd hr he hj t) (h₃.single h₂ hz hv hd hr he hj t)
  have := g.compare (n := 1) (l := 616) h₁ hp hq (by decide) t hh
  omega

theorem Frame.exclude (h : Frame 8 P Q R f J) : False := by
  obtain ⟨U,V,W,a,g,hs⟩ := h.diagonal
  obtain ⟨U',V',W',v,S,t,hs',ht⟩ := g.prepare hs
  have h₁ := t.pair hs'
  rcases hs' with ⟨_,hp⟩|⟨hn,h₀,ha⟩
  · exact t.whole h₁ hp ht
  exact t.split h₁ ht hn h₀ ha

theorem thirtySixth (g : Routed P Q H z 2 3 91 14 91 14 7 1 7 6 6 ⟨91,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := input g.toBranch
  exact h.exclude

end J2.SixPair
