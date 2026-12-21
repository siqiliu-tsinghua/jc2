module

public import J2.ThreeNinetyOne.Eleven.Anchor
public import J2.ThreeNinetyOne.Eleven.MeanWeight
public import J2.ThreeNinetyOne.Eleven.Coupled

/-! # The two response equations with the extra low coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j : ℕ}

open GD

variable [CharZero K]
    {a₁ a₂ a₃ b₁ b₂ b₃ d₁ w₁ t₁ : K[X]}

theorem mean_drift (e : System f g a₁ b₁ a₂ b₂ a₃ b₃ β z J)
    (hc : Coupled f g h d₁ w₁ l β z J u v c d)
    (ha : a₁ = drift 24 4 u v f)
    (ht : X^6 ∣ a₁+4*f*t) : X^6 ∣ d₁+h*t := by
  have hi := hc.fourth.lower (by decide : 6 ≤ 55)
  have hj : Agree 6 a₁ (4*h^3*d₁) := by
    rw [ha,hc.change,← drift_power]; exact drift_congr hi _ _ _ _
  have hh := (hj.add (((Agree.refl 4).mul hi).mul (.refl t))).symm.dvd ht
  apply (xpow_cancel (f := 4*h^3) (by norm_num [hc.origin,e.nz])).mp
  rwa [show 4*h^3*(d₁+h*t) = 4*h^3*d₁+4*h^4*t by ring]

/-- Everything here is in one variable. The two responses and the missing
coefficient use the same first displacement and the same quadratic parameter. -/
structure Conditions (f g h d₁ w₁ l t : K[X]) (β z J u v c d : K) : Prop extends
    Coupled f g h d₁ w₁ l β z J u v c d where
  nz : β ≠ 0
  jn : J ≠ 0
  df : f.natDegree = 22
  dg : g.natDegree = 27
  top : GD.theta 5 4 f g = C (-J)*X^49
  mean : X^6 ∣ d₁+h*t
  absent : missingMean t z

theorem Model4.conditions (e : Model4 A B β z J)
    (ht : Light 24 A t) (he : missingMean t z) :
    ∃ (f g h d₁ w₁ l : K[X]) (u v c d : K), Conditions f g h d₁ w₁ l t β z J u v c d := by
  have hs := e.system
  obtain ⟨h,d₁,w₁,l,u,v,c,d,ha,hc⟩ := hs.coupled_with
  rw [quartic_eq e.axes.1] at ht
  obtain ⟨_,_,_,hm⟩ := centered ht
  exact ⟨_,_,_,_,_,_,_,_,_,_,hc,hs.nz,hs.jn,hs.degrees.1,hs.degrees.2,hs.top,
    mean_drift hs hc ha hm,he⟩

theorem conditions [IsAlgClosed K]
    (e : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩) :
    ∃ (f g h d₁ w₁ l t : K[X]) (β z J u v c d : K), Conditions f g h d₁ w₁ l t β z J u v c d := by
  obtain ⟨U,V,W,β,J,δ,h,hp,hq,t,ht,hd,h₁,h₂⟩ := anchored_boxes e
  have hn : t.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,ht]
    exact neg_ne_zero.mpr h.nz
  obtain ⟨r,s,hs,hr⟩ := arc_pair hn δ
  obtain ⟨A,B,he,hl⟩ := h.model4_at hp hq h₁ h₂ hs hr
  obtain ⟨f,g,h,d₁,w₁,l,u,v,c,d,hc⟩ := he.conditions hl (symmetric_mean hd hs hr)
  exact ⟨f,g,h,d₁,w₁,l,_,_,_,_,u,v,c,d,hc⟩

end J2.ThreeNinetyOne.Eleven
