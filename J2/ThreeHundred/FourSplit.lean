module

public import J2.CoverTilt.Orbit
public import J2.FourSplit.Inner
public import J2.Poles.SideCap
public import J2.Poles.Light
public import J2.Path.SideOrbits

/-! # The four-plus-four reciprocal column above the sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem fifteenth (g : Routed P Q H z 2 3 80 20 44 12 4 1 4 3 7
    ⟨80,20,[(⟨80,20,9,2,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,W,s,ho,hl'⟩ := hp.head.orbits
  have hh : 20 = 12+2*l := s.rise
  have hl : l = 4 := by omega
  subst l
  change PositiveSide P Q L 2 3 100 80 20 44 12 9 2 4 20 7 at s
  obtain ⟨a,ha,ha'⟩ := CoverTilt.single s.col_ne ho hl'
  have h := g.toBranch
  obtain ⟨U,V,J,hg,α,β,hw⟩ := side_rows h s rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by intro i h₁ h₂; omega)
  obtain ⟨hU,hV⟩ := hw (z^4)
  have f := hg.translate (z^4)
  have hi : FourSplit.Inner (center (z^4) U) (center (z^4) V)
      ((GD.unitLeading (col H)).comp (X+C (z^4))) J := by
    refine ⟨f,?_,?_,hU.cap,hV.cap⟩
    · rw [order_comp hg.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,
        GD.unit_order h.col_ne,h.col_order]
    intro x hx
    rw [order_comp hg.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,GD.unit_order h.col_ne]
    exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using hx)
  obtain ⟨_,hu⟩ := ha' α 2
  obtain ⟨_,hv⟩ := ha' β 3
  refine hi.impossible (inv_ne_zero ha) (hU.center (by decide) ha ?_ hu)
    (hV.center (by decide) ha ?_ hv)
  · rw [f.first]
    simpa only [natDegree_pow,f.degree] using (f.monic.pow 2).coeff_natDegree
  · rw [f.second]
    simpa only [natDegree_pow,f.degree] using (f.monic.pow 3).coeff_natDegree

end J2.ThreeHundred
