module

public import J2.FourHundred.Table
public import J2.Sixteen380.Fourth
public import J2.RationalMinors.PowerCrossing

/-! # The sixth residue minor at the unique elevenfold point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles Cluster RationalMinors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track21 (g : Routed P Q H z 3 5 64 16 60 16 4 1 4 3 11 ⟨60,4,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,J,R,S,h,hK,hP,hQ⟩ := profiles g.toBranch g.centered rfl (by decide)
  have t : Sixteen380.ElevenPoint (center (z^4) U) (center (z^4) V)
      ((GD.unitLeading (col H)).comp (X+C (z^4))) J := by
    refine ⟨h.translate _,?_,?_⟩
    · rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),
        eval_add,eval_X,eval_C,zero_add,hz]
    intro a ha
    rw [order_comp h.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact hl _ (by simpa)
  obtain ⟨B,L,hT,hb,hc⟩ := hP.pair hQ hK (by decide : 0 < 3)
    (by decide : 0 < 2) (e := 4) rfl (by decide : 0 < 120) 5 (z^4)
  obtain ⟨hd,hn⟩ := t.sixth hb hT
  exact hn (hc (by decide : 0 < 6) (by decide) (by decide : 34 < 120)
    (n := 134) (by decide) (by decide) hd)

end J2.FourHundred
