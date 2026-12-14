module

public import J2.DoubleFour.Reduction
public import J2.DoubleFour.System

/-! # The equality case at degree fifteen needs only four moments -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

open scoped Classical

theorem PowerMoments.no_four {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f S : Polynomial K} {z : K}
    (h : PowerMoments f 2 3 4) (hf : f.Monic) (hd : f.natDegree = 15)
    (hc : Clock 4 5 f S 1) (hz : f.rootMultiplicity z = 1)
    (ht : ∀ t, f.rootMultiplicity t ≤ 2) (hs : (group f 2).Nonempty) : False := by
  obtain ⟨_,_,_,_,_,_,hd',ha,hm,hg,da,dm,dg,hb,he⟩ := DoubleFour.reduce h hf hd hc hz ht hs
  exact DoubleFour.no_clock hd' ha hm hg da dm dg hb he

end J2.Poles
