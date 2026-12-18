module

public import J2.Nine350.Cert
public import J2.GD.JetNonzero
public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit

/-! # The ninefold root in degree (280,350) -/

@[expose] public section
noncomputable section
namespace J2.Nine350
open Polynomial Residue Poles
open scoped Classical

open TwoHundred.Seven.Cert in
theorem test : GD.JetNonzero 41 5 4 7 9 1 2 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl Cert.five_test Cert.unit_test Cert.exclude

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z J : K} {A B W : K[X]}

private theorem pole (h : EndForm 4 5 9 5 A B z J) (hn : J ≠ 0)
    (hd : W.degree < 36) (hr : W.coeff 35 = 0) (ht : A^1 ∣ X^0*B^1-W) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 16) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 t.rp (by decide : 0 < 2+1) t.jet.base
  have hv := t.jet_nonzero (m := 7) (n := 9) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 41) (by decide) (by decide) (by decide) hl hl' test
  exact hv (t.missing (p := 1) (j := 1) (d := 2) (w := 0) (by decide) (by decide)
    (by decide) rfl rfl hd hr ht hl)

theorem selected {U V : Plane K} {f : K[X]}
    (v : RatioMoment.Selected 4 5 20 4 15 9 1 1 U V f J z) : False := by
  obtain ⟨A,B,T,x,he,hd,hr,ht⟩ := v.read (w := 0) (i := 22) (N := 200) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 11 5) rfl rfl (by decide) rfl (by decide) (by decide)
    (by decide +kernel)
  exact pole he (by norm_num [v.jn]) hd hr ht

theorem exclude (g : Branch P Q H z 70 4 5 55 15 5 1 20 4 9) : False := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 5) (by decide) (by decide +kernel)
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  have v := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 1) 1
    (by decide) (by decide) (by decide) (by decide)
  exact selected v

end J2.Nine350
