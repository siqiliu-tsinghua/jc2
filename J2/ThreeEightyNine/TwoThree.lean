module

public import J2.ThreeEightyNine.TwoRemainder
import J2.ThreeEightyNine.Jet.Layout
import J2.ThreeEightyNine.Jet.Samples
public import J2.ThreeEightyNine.EightDerivative

/-! # The last three-site configuration with split (2,3) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical
open Eightfold
open TwoFiftyFive.Triple (part)
open ClockReduction

omit [CharZero K] [IsAlgClosed K] in
theorem ShortJet.congr {F N V E : K[X]} {b a : K} (h : ShortJet F N b a V E) :
    F^2 ∣ (X-C b)*N-E := by
  obtain ⟨H,hH⟩ := h.lift
  refine ⟨(X-C b)*H+C a,?_⟩
  linear_combination (X-C b)*hH + h.identity

private theorem Three.samples (g : Three P Q R T f J p n) {F L W : K[X]} {r : K}
    (h : Mother f F L W r) (a : K) (ha : a ∈ group f 8) :
    ∃ k, J2.ThreeEightyNine.Jet.Angle k ∧ J2.ThreeEightyNine.Jet.Sample F L (numer T F 1) J (entry (T 2) 3 65) a k := by
  obtain ⟨hn,he,k,hk,_,hs⟩ := g.polar h ha
  exact ⟨k,hk,hn,he,hs,(g.derivatives h ha).1⟩

theorem Three.no_two_three (g : Three P Q R T f J 2 3) : False := by
  obtain ⟨s,m,r,hs,he,h0,h1,h8,hw,hm⟩ := g.mother_sites
  obtain ⟨a,b,c,i,k,ht,hab,hbc,hca,hi,hk,ha,hb,hc⟩ :=
    J2.ThreeEightyNine.Jet.order g.sites (g.samples hm)
  have h : J2.ThreeEightyNine.Jet.Layout s m r a b c :=
    ⟨hm.ne,hs,he,h0,h1,h8.trans ht,hab,hbc,hca,hw⟩
  have hf : part s id m 8 = J2.ThreeEightyNine.Jet.cubic a b c := h.cubic id
  obtain ⟨t,d,V,E,hj⟩ := g.short_jet hm
  rw [hf] at ha hb hc hj
  obtain ⟨_,_,_,_,_,_,hx,hp⟩ := J2.ThreeEightyNine.Jet.assemble hab hbc hca g.jn hi hk ha hb hc
    hj.congr hj.degree
  exact h.impossible hx hp

end J2.ThreeEightyNine.Eights
