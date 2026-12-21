module

public import J2.TwentyFour396.Frame
import J2.TwentyFour396.SevenClose
import J2.TwentyFour396.ContactRead
import J2.TwentyFour396.Double
import J2.TwentyFour396.Degrees

/-! # Exclusion of the (297,396) route through the mass of twenty-four -/

@[expose] public section
namespace J2
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z J β : K}

namespace TwentyFour396

theorem Stage.exclude (g : Stage P Q H f L J β) (hp : Box P 3) (hq : Box Q 4) : False := by
  obtain ⟨a,w,O,ha,hw,ho,hf,h₇,h₁,hchar,hr⟩ := g.sites
  obtain ⟨r,hu,hv,far⟩ := g.spans hp hq
  obtain ⟨h,D,cap⟩ := far.cap hu ha
  obtain ⟨α,γ,J',hα,hγ,hchild⟩ := g.childFace r
  obtain ⟨heavyP,topP,k,layers⟩ := prepared_layers hchild g.orbits ha ho hf h₇
    hu hv hα hγ g.jn (g.slid r) h D
  have lightP := prepared_light hchild g.orbits ha hw h₁ hu h D
  obtain ⟨R,topR,cube,cubic,contact⟩ := root_of_sites ho hw heavyP topP
    (hu.zero_site _ _ _ _) lightP
  obtain ⟨d,l,v,hd,hβ,hr',centre⟩ := choose_centre ha g.nonzero r h D
  have upper := translated_bound hu hp ha hd hβ hr' centre _ rfl heavyP (cap _)
  have quadratic := read_quadratic (scaled_cap (cap _)) cube upper topR
    (inv_ne_zero (sub_ne_zero.mpr ho.symm))
  refine layers.exclude cubic (quadratic.boundary contact centre ?_) (red_inverse hr)
  intro i n _ _
  rw [turned_row,slice_coeff,coeffX_coeff]

end TwentyFour396

theorem ThreeNinetyEight.track30 (g : Routed P Q H z 3 4 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,_,h,hp,hq⟩ := TwentyFour396.frame g
  exact h.exclude hp hq

end J2
