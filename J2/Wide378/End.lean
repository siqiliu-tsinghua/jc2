module

public import J2.Wide378.TwentyFour
public import J2.Wide378.Thirty.Rows
public import J2.Wide378.Thirty.Angle

/-! # The wide 2 to 3 edge with multiplicities 21, 24 and 30 -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

open GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : K[X]} {a J z : K}

namespace Thirty

private theorem terminal (h : Pair P Q f 1 J) :
    ∃ A B u, Terminal 2 3 11 2 27 (border (Cluster.focus 1 2 22 (center 1 P)))
      (border (Cluster.focus 1 2 33 (center 1 Q))) A B u (2*J) := by
  have t := h.terminal (t := 1) rfl
  obtain ⟨R,hr,_⟩ := order_factor h.monic.ne_zero 1
  rw [h.roots _ rfl] at hr
  have hL : 2*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  have ht := t.endForm (h.chart (h.roots 1 rfl) (by decide)) .refl h.first h.second
    (h.centered 1) hr (d := 1) rfl (by decide) rfl
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  obtain ⟨A,B,hh⟩ := ht.compress (q := 27) hL (by decide) (by decide) (by decide) rfl
  exact ⟨A,B,_,hh⟩

theorem Frame.exclude (h : Frame P Q f a J) : False := by
  obtain ⟨U,V,p,j,g,α,β,L,h₁,s⟩ := h.align
  obtain ⟨A,B,u,ha⟩ := terminal s.pair
  obtain ⟨k,hk,dk⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 12) ha.jet.base
  obtain ⟨b,e,T,hp⟩ := Tests.probes h₁ s
  exact nonzero ha hk (by omega) (hp.vanishing ha hk)

end Thirty

theorem track27 (g : Routed P Q H z 2 3 90 36 90 36 3 1 18 2 30 ⟨90,9,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := Thirty.input g
  exact h.exclude

end J2.Wide378
