module

public import J2.ThreeSeventyNine.QuintJet
public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Path.Apply

/-! # The linear test of the squared ratio at degree 378 and slope eleven fourths -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem half_jet {A B T : K[X]} (h : EndForm 4 9 5 4 A B z J) (hn : J ≠ 0)
    (hd : T.degree < 80) (hr : T.coeff 79 = 0) (ht : A^4 ∣ X^1*B^2-T) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 16) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 2 t.rp (by decide : 0 < 3+1) t.jet.base
  have hv := t.jet_nonzero (m := 5) (n := 11) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 47) (by decide) (by decide) (by decide) hl hl' QuintJet.test
  exact hv (t.missing (p := 2) (j := 4) (d := 3) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr ht hl)

theorem seventh (g : Routed P Q H z 4 9 35 7 35 7 7 1 14 6 5 ⟨35,7,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 8) rfl rfl
  have t := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 4) 2
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨A,B,T,x,s,hd,h₀,hdiv⟩ := t.read (i := 33) (N := 640)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 11 4) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) (by decide +kernel)
  exact half_jet s (by norm_num [h.jn]) hd h₀ hdiv

end J2.ThreeSeventyNine
